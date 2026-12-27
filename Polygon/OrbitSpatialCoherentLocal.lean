import Polygon.OrbitSpatialCoherentBall

/-! # Local multipliers of a smooth packet only need bounds on its support -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Metric
open scoped ContDiff
variable {a f : Plane → ℂ} {d : ℕ} {M L : ℝ}

structure LocalJets (f : Plane → ℂ) (d : ℕ) (L : ℝ) : Prop where
  smooth : ∀ x ∈ disk, ContDiffAt ℝ ∞ f x
  bound : ∀ j ≤ d, ∀ x ∈ disk, ‖iteratedFDeriv ℝ j f x‖ ≤ L

lemma product_pointwise (ha : BallJets a d M)
    (k : ℕ) (x : Plane) (hf : ContDiffAt ℝ ∞ f x) :
    ‖iteratedFDeriv ℝ k (fun y => f y * a y) x‖ ≤
    ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (k-i) a x‖ := by
  have h : ContDiffAt ℝ k f x := hf.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨S,hS,ho,hs⟩ := _root_.mem_nhds_iff.mp (h.eventually (by simp))
  have hu : ContDiffOn ℝ k f S := fun y hy => (show ContDiffAt ℝ k f y from hS hy).contDiffWithinAt
  have he (φ : Plane → ℂ) (l : ℕ) :
      iteratedFDerivWithin ℝ l φ S x = iteratedFDeriv ℝ l φ x :=
    iteratedFDerivWithin_of_isOpen l ho hs
  simpa only [he] using norm_iteratedFDerivWithin_mul_le hu
    (ha.smooth.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn ho.uniqueDiffOn hs
    (n:=k) le_rfl

theorem BallJets.multiply (ha : BallJets a d M)
    (hsmooth : ∀ x ∈ tsupport a, ContDiffAt ℝ ∞ f x)
    (hbound : ∀ j ≤ d, ∀ x ∈ tsupport a, ‖iteratedFDeriv ℝ j f x‖ ≤ L)
    (hl : 0 ≤ L) (hm : 0 ≤ M) :
    BallJets (fun y => f y * a y) d (2^d * L * M) := by
  refine ⟨contDiff_iff_contDiffAt.mpr (fun x => ?_),
    (show tsupport (f*a) ⊆ tsupport a from tsupport_mul_subset_right).trans ha.supported,?_⟩
  · by_cases hx : x ∈ tsupport a
    · exact (hsmooth x hx).mul ha.smooth.contDiffAt
    have he := notMem_tsupport_iff_eventuallyEq.mp hx
    apply (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    simp [hy]
  intro k hk x hx
  by_cases hu : x ∈ tsupport a
  case neg =>
    have hz : iteratedFDeriv ℝ k (fun y => f y * a y) x = 0 := by
      by_contra hn
      exact hu ((show tsupport (f*a) ⊆ tsupport a from tsupport_mul_subset_right)
        (support_iteratedFDeriv_subset k hn))
    rw [hz,norm_zero]
    positivity
  refine (product_pointwise ha k x (hsmooth x hu)).trans ?_
  have hs : (∑ i ∈ Finset.range (k+1), (k.choose i:ℝ)) = 2^k := by
    exact_mod_cast Nat.sum_range_choose k
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) hk) hl) hm)
  rw [←hs,Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_le_sum (fun i hi => ?_)
  have hi' := (Nat.le_of_lt_succ (Finset.mem_range.mp hi)).trans hk
  exact mul_le_mul (mul_le_mul_of_nonneg_left (hbound i hi' x hu) (by positivity))
    (ha.bound _ ((Nat.sub_le _ _).trans hk) x hx) (norm_nonneg _) (by positivity)

theorem LocalJets.mul (hf : LocalJets f d L) (ha : BallJets a d M)
    (hl : 0 ≤ L) (hm : 0 ≤ M) :
    BallJets (fun y => f y * a y) d (2^d * L * M) :=
  ha.multiply (fun x hx => hf.smooth x (ha.supported hx))
    (fun j hj x hx => hf.bound j hj x (ha.supported hx)) hl hm

end Polygon.Transfer.NormalForm.Sectors.Coherent
