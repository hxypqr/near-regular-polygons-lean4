import Polygon.OrbitActualCluster
import Polygon.OrbitWordParamConeJetCompact

/-! The strict symbol coefficients are canonical. Local expansions on different
angular charts therefore glue without a choice of angular coordinates. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff

def Develops (f : ℝ → ℂ) (a : ℕ → ℂ) :=
  ∀ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ q : ℝ, 0 < q →
    q^(k+1) * ‖f q - symbol a k q‖ ≤ M

theorem Develops.unique {f : ℝ → ℂ} {a b : ℕ → ℂ}
    (ha : Develops f a) (hb : Develops f b) : a = b := by
  funext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    obtain ⟨A,hA,hf⟩ := ha k
    obtain ⟨B,hB,hg⟩ := hb k
    have hu (q : ℝ) (hq : 0 < q) : q * ‖a k - b k‖ ≤ A+B := by
      have he : symbol a k q - symbol b k q = (Complex.I / (q:ℂ))^k * (a k - b k) := by
        have hh : ∑ i ∈ Finset.range k, (Complex.I / (q:ℂ))^i * a i =
            ∑ i ∈ Finset.range k, (Complex.I / (q:ℂ))^i * b i :=
          Finset.sum_congr rfl fun i hi => by rw [ih i (Finset.mem_range.mp hi)]
        simp only [symbol,Finset.sum_range_succ,hh,mul_sub,add_sub_add_left_eq_sub]
      calc
        _ = q^(k+1) * ‖symbol a k q - symbol b k q‖ := by
          rw [he,norm_mul,norm_pow,norm_div,Complex.norm_I,Complex.norm_real,Real.norm_eq_abs,
            abs_of_pos hq,pow_succ,div_pow,one_pow]
          field_simp
        _ ≤ q^(k+1) * (‖f q - symbol a k q‖ + ‖f q - symbol b k q‖) := by
          have h := norm_sub_le_norm_sub_add_norm_sub (symbol a k q) (f q) (symbol b k q)
          rw [norm_sub_rev (symbol a k q) (f q)] at h
          exact mul_le_mul_of_nonneg_left h (by positivity)
        _ ≤ A+B := by rw [mul_add];exact add_le_add (hf q hq) (hg q hq)
    by_contra hne
    have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have h := hu ((A+B)/‖a k - b k‖ + 1) (by positivity)
    rw [add_mul,div_mul_cancel₀ _ hn.ne',one_mul] at h
    linarith

def extracted (f : ℝ → ℂ) : ℕ → ℂ := Classical.epsilon (Develops f)

lemma Develops.extracted_eq {f : ℝ → ℂ} {a : ℕ → ℂ} (ha : Develops f a) :
    extracted f = a :=
  Develops.unique (Classical.epsilon_spec (show ∃ b, Develops f b from ⟨a,ha⟩)) ha

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} {V : Bool → Set Rays} {P : Bool → X → Rays} {W : Slab} {T d : ℝ}

def canonical (W : Slab) (P : Bool → X → Rays) (k : ℕ) (x : X) :=
  extracted (fun q => W.exactAmplitude P 1 q 0 x) k

open Metric in
theorem canonical_near (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    {x : X} (hp : ∀ b, P b x ∈ V b)
    (hs : ∀ᶠ v in 𝓝 x, ∀ b, ContDiffAt ℝ ∞ (P b) v)
    (hr : ∀ v, (P true v).2 = (P false v).2) :
    ∀ᶠ y in 𝓝 x, ∀ k, ContDiffAt ℝ ∞ (W.canonical P k) y := by
  obtain ⟨L,hL,hl⟩ := exists_between hw
  choose U hU hu using fun b => (H b).thicken_to (hp b) hL
  have he : ∀ᶠ v in 𝓝 x, ∀ b, P b v ∈ U b :=
    eventually_all.mpr (fun b => (hs.self_of_nhds b).continuousAt (hU b))
  obtain ⟨a,ha,hv⟩ := nhds_basis_closedBall.mem_iff.mp (he.and hs)
  have hc := isCompact_closedBall x a
  obtain ⟨A,R,-,hA,hR,h⟩ := strict_retarded_pair (P:=P) hu (W:=W) (by rwa [sub_zero]) hc
    (fun b _ hy => (hv hy).1 b) (fun b _ hy => (hv hy).2 b) (fun _ _ => hr _)
  have hd (y) (hy : y ∈ closedBall x a) :
      Develops (fun q => W.exactAmplitude P 1 q 0 y) (fun i => A i y) := by
    intro k
    obtain ⟨M,hM,hm⟩ := (hR k).scaled_bound k 0
    refine ⟨M,hM,?_⟩
    intro q hq
    have hn : q/1 ≠ 0 := by positivity
    dsimp only
    rw [exactAmplitude,h k y hy 1 q 0 hn,inv_mul_cancel_left₀ (show
      phase (q/1*(arrival P y-0)) ≠ 0 from Complex.exp_ne_zero _),div_one,
      add_sub_cancel_left]
    simpa only [norm_iteratedFDeriv_zero,Jet.scaled,Pi.smul_apply,smul_eq_mul,abs_of_pos hq]
      using hm q y hy
  filter_upwards [ball_mem_nhds x ha] with y hy k
  refine (hA k y (ball_subset_closedBall hy)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ball.mem_nhds hy] with z hz
  exact congrFun (hd z (ball_subset_closedBall hz)).extracted_eq k

end Polygon.Transfer.NormalForm.Cone.Slab
