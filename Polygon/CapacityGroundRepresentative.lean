import Polygon.CapacityWeakExpansion
import Polygon.BridgeGroundLipschitz
import Polygon.BridgeGroundPositive

/-! # Strict positivity of any normalized first mode with nonnegative integral -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Set Filter Topology
open Tail.Physical

lemma strict_mean {K : Body} {F : Plane → ℝ} (hc : Continuous F)
    (hv : ∀ x, x ∉ interior K.pts → F x = 0)
    (hm : 0 ≤ ∫ x in K.pts, F x)
    (hp : ∀ x ∈ interior K.pts, ∀ y ∈ interior K.pts, 0 < F x * F y)
    {x : Plane} (hx : x ∈ interior K.pts) : 0 < F x := by
  have hs : Function.support F ⊆ K.pts := by
    intro y hy
    by_contra h
    exact hy (hv y (mt (@interior_subset _ _ K.pts y) h))
  have hi : Integrable F := hc.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact K.compact hs)
  have h₁ : 0 ≤ ∫ y, F y := by rwa [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun y hy => hv y (mt (@interior_subset _ _ K.pts y) hy))] at hm
  have hg : 0 < ∫ y, F x * F y := by
    refine integral_pos_of_integrable_nonneg_nonzero (continuous_const.mul hc)
      (hi.const_mul _) ?_ (x := x) (hp x hx x hx).ne'
    intro y
    by_cases hy : y ∈ interior K.pts
    · exact (hp x hx y hy).le
    change 0 ≤ F x * F y
    rw [hv _ hy,mul_zero]
  rw [integral_const_mul] at hg
  exact pos_of_mul_pos_left hg h₁

variable {K : Body} {z : Strict.Pair}

theorem positive_representative (hz : z ∈ Strict.H0 K) (hw : Strict.Weak K z (eigen K 0))
    (hn : ‖z.1‖ = 1) (hm : 0 ≤ ∫ x in K.pts, z.1 x) :
    ∃ F : Plane → ℝ, Continuous F ∧ ⇑z.1 =ᵐ[volume] F ∧
      ∀ x ∈ interior K.pts, 0 < F x := by
  obtain ⟨c,hc,he⟩ := weak_ground hz hw hn
  let F (x : Plane) := c * pointMode K 0 x
  have hF : Continuous F := continuous_const.mul (pointMode_continuous K 0)
  have ha : ⇑z.1 =ᵐ[volume] F := by
    rw [he]
    filter_upwards [Lp.coeFn_smul c (e K 0),pointMode_ae K 0] with x h h'
    exact h.trans (congrArg (c * ·) h'.symm)
  rw [integral_congr_ae (ae_restrict_of_ae ha)] at hm
  refine ⟨F,hF,ha,fun x hx => strict_mean hF ?_ hm ?_ hx⟩
  · intro y hy
    unfold F
    rw [pointMode_outside K 0 hy,mul_zero]
  · intro p hp q hq
    unfold F
    rw [mul_mul_mul_comm,← sq,hc,one_mul]
    exact ground_product_pos hp hq

end Polygon.CornerRate.Kernel
