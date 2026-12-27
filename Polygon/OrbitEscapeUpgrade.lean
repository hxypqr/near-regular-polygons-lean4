import Polygon.OrbitEscapeTaylor

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff Classical

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

/-! Uniform control of moving test functions. -/
namespace Escape

variable {ι : Type} {U V : ℝ → ℝ → ι → Plane → ℂ}
    {T : ℝ → ℝ → Set ι} {D₀ : ℝ → ℝ → Set Plane}

def PairRapid (T : ℝ → ℝ → Set ι) (D₀ : ℝ → ℝ → Set Plane)
    (U V : ℝ → ℝ → ι → Plane → ℂ) (a : ℝ → Plane → ℂ) :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    ∀ y ∈ T h s, ‖∫ v in D₀ h s, a (h*s) v * U h s y v * V h s y v‖ ≤ B*h^k

lemma mul_int {K : Set Plane} (hK : IsCompact K) {g : Plane → ℂ}
    (hg : ContDiff ℝ ∞ g) (hs : Function.support g ⊆ K)
    {u v : Plane → ℂ} {B : ℝ} (hu : Measurable u) (hv : Measurable v)
    (hb : ∀ x, ‖u x‖ ≤ B ∧ ‖v x‖ ≤ B) :
    Integrable (fun x => g x * u x * v x) := by
  have hi : Integrable g := hg.continuous.integrable_of_hasCompactSupport
    (hK.of_isClosed_subset (isClosed_tsupport g) (closure_minimal hs hK.isClosed))
  exact (hi.mul_bdd hu.aestronglyMeasurable (Eventually.of_forall fun x => (hb x).1)).mul_bdd
    hv.aestronglyMeasurable (Eventually.of_forall fun x => (hb x).2)

set_option maxHeartbeats 1200000 in
theorem upgrade {f : ℝ × Plane → ℂ} (hf : ContDiff ℝ ∞ f)
    {K : Set Plane} (hK : IsCompact K)
    (hu : ∀ᶠ t in 𝓝 (0:ℝ), Function.support (fun v => f (t,v)) ⊆ K)
    (hb : ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ y ∈ T h s, Measurable (U h s y) ∧ Measurable (V h s y) ∧
        ∀ v, ‖U h s y v‖ ≤ M/h ∧ ‖V h s y v‖ ≤ M/h)
    (ht : ∀ g : Plane → ℂ, ContDiff ℝ ∞ g → Function.support g ⊆ K →
      PairRapid T D₀ U V (fun _ => g)) :
    PairRapid T D₀ U V (fun t v => f (t,v)) := by
  intro k
  obtain ⟨M,hM,hb⟩ := hb
  obtain ⟨a,R',hR',ha,he⟩ := expand hf hK hu (k+1)
  choose B hB h' using fun j => ht (a j) (ha j).1 (ha j).2 k
  let I := Finset.range (k+1+1)
  let W := R' * M^2 * volume.real K
  have hw : 0 ≤ W := by unfold W; positivity
  refine ⟨(∑ j ∈ I, B j)+W,add_nonneg (Finset.sum_nonneg fun j _ => hB j) hw,?_⟩
  obtain ⟨δ,hδ,hv⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hu
  filter_upwards [hb,he,(eventually_all_finset I).mpr (fun j _ => h' j),
      self_mem_nhdsWithin,(eventually_le_nhds (lt_min hδ zero_lt_one)).filter_mono nhdsWithin_le_nhds]
    with h hcost herror hterms (hh : 0 < h) hmax s hs y hy
  obtain ⟨hU,hV,hc⟩ := hcost s hs y hy
  have ht₀ : 0 ≤ h*s := mul_nonneg hh.le hs.1
  have ht₁ : h*s ≤ h := mul_le_of_le_one_right hh.le hs.2
  have hs' := hv (show h*s ∈ closedBall (0:ℝ) δ by
    rw [mem_closedBall,dist_zero_right,Real.norm_of_nonneg ht₀]
    exact ht₁.trans (le_min_iff.mp hmax).1)
  let G := fun v => f (h*s,v) * U h s y v * V h s y v
  let A := fun j v => ((h*s:ℝ):ℂ)^j * (a j v * U h s y v * V h s y v)
  have hg : Integrable G :=
    mul_int hK (hf.comp (f:=fun v => (h*s,v)) (by fun_prop)) hs' hU hV hc
  have hi (j) (_ : j ∈ I) : Integrable (A j) :=
    (mul_int hK (ha j).1 (ha j).2 hU hV hc).const_mul _
  let P₀ := fun v => ∑ j ∈ I, A j v
  have hp : Integrable P₀ := integrable_finsetSum I hi
  have hmain : ‖∫ v in D₀ h s, P₀ v‖ ≤ (∑ j ∈ I, B j)*h^k := by
    unfold P₀
    rw [integral_finsetSum _ (fun j hj => (hi j hj).integrableOn),Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj => ?_)
    unfold A
    rw [integral_const_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg ht₀]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ ht₀ (ht₁.trans (le_min_iff.mp hmax).2))).trans (hterms j hj s hs y hy)
  have herr : ‖∫ v in D₀ h s, (G v - P₀ v)‖ ≤ W * h^k := by
    let b := (R'*M^2)*h^k
    have hb₀ : 0 ≤ b := by unfold b; positivity
    have hb₁ : Integrable (K.indicator fun _ => b) :=
      (integrableOn_const hK.measure_lt_top.ne).integrable_indicator hK.measurableSet
    refine (norm_integral_le_of_norm_le (hb₁.integrableOn (s:=D₀ h s)) ?_).trans ?_
    · filter_upwards with v
      by_cases hv : v ∈ K
      · rw [indicator_of_mem hv]
        have hd : G v - P₀ v = (f (h*s,v) - ∑ j ∈ I, ((h*s:ℝ):ℂ)^j * a j v) *
            U h s y v * V h s y v := by
          simp only [G,P₀,A,sub_mul,Finset.sum_mul,mul_assoc]
        rw [hd,norm_mul,norm_mul]
        refine (mul_le_mul (mul_le_mul (herror s hs v) (hc v).1 (norm_nonneg _) (by positivity))
          (hc v).2 (norm_nonneg _) (by positivity)).trans ?_
        unfold b
        apply le_of_eq
        field_simp
        ring
      have hz : f (h*s,v) = 0 := by_contra fun h => hv (hs' h)
      have hz' (j) : a j v = 0 := by_contra fun h => hv ((ha j).2 h)
      simp [G,P₀,A,hz,hz',hv]
    · refine (setIntegral_le_integral hb₁ (Eventually.of_forall
        (fun _ => indicator_nonneg (fun _ _ => hb₀) _))).trans ?_
      rw [integral_indicator hK.measurableSet,setIntegral_const,smul_eq_mul]
      unfold b W
      exact le_of_eq (by ring)
  rw [integral_sub hg.integrableOn hp.integrableOn] at herr
  rw [norm_sub_rev] at herr
  rw [add_mul]
  exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hmain herr)

end Escape
end Polygon.Transfer.NormalForm.Sectors
