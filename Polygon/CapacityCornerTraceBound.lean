import Polygon.CapacityCornerWindow
import Polygon.CapacityCornerDisks

/-! If a scalar representative has a nonzero limiting value at a
boundary point, its local lower bound forces a positive energy cost
that is independent of the size of the neighborhood. -/

noncomputable section
namespace Polygon.Strict
open Set Metric Filter MeasureTheory
open scoped Topology

variable {K : Body} {x y : Plane} {d a : ℝ} {z : Pair}

theorem boundary_cost (hz : z ∈ H0 K) (hx : x ∈ frontier K.pts)
    (hd : 0 < d) (hy : closedBall y d ⊆ interior K.pts)
    {U : Set Plane} (hu : U ∈ 𝓝 x)
    (hf : ∀ᵐ p ∂volume, p ∈ U ∩ interior K.pts → a^2 ≤ a * z.1 p) :
    d^2 * size 1 * a^2 ≤ ‖(2:ℝ) • (x-y)‖^2 * ‖z.2‖^2 := by
  obtain ⟨s,hs,c,hA,ho⟩ := twin_disks hx hd hy hu
  let A := closedBall c (s*d)
  have hm := boundary_window hz ho a
  have hi : IntegrableOn (fun p => 2*a * z.1 p) A volume :=
    (((Lp.memLp z.1).locallyIntegrable (by norm_num)).integrableOn_isCompact
      (isCompact_closedBall c (s*d))).const_mul _
  have hl : (∫ _ in A, 2*a^2) ≤ ∫ p in A, 2*a * z.1 p := by
    refine integral_mono_ae (integrableOn_const measure_closedBall_lt_top.ne) hi ?_
    filter_upwards [ae_restrict_mem (show MeasurableSet A from measurableSet_closedBall),
      ae_restrict_of_ae hf] with p hp h
    change 2*a^2 ≤ 2*a * z.1 p
    linarith [h (hA hp)]
  have hv : volume.real A = (s*d)^2 * size 1 := by
    simpa [A,Plane,size,disk] using Measure.addHaar_real_closedBall' volume c (mul_pos hs hd).le
  rw [setIntegral_const,smul_eq_mul] at hl
  have h := hl.trans hm
  change volume.real A * (2*a^2) ≤ volume.real A * a^2 + _ at h
  rw [hv,norm_smul,Real.norm_of_nonneg hs.le,mul_pow,mul_pow] at h
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
  linarith

end Polygon.Strict
