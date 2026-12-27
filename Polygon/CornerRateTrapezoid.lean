import Polygon.CornerRateSupport

/-! Lebesgue area in orthonormal support coordinates. A radial slice
over a side is a triangle, computed here by direct Fubini integration. -/

noncomputable section
namespace Polygon.CornerRate
open Real Set Tangential MeasureTheory Filter

def frame (θ : ℝ) : Plane →ₗᵢ[ℝ] Plane where
  toFun x := !₂[face θ x,tangent θ x]
  map_add' x y := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  map_smul' a x := by
    apply PiLp.ext
    intro i
    fin_cases i <;> simp
  norm_map' x := by
    have h : ‖(!₂[face θ x,tangent θ x] : Plane)‖^2 = ‖x‖^2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simpa [add_comm] using frame_norm θ x
    change ‖(!₂[face θ x,tangent θ x] : Plane)‖ = ‖x‖
    nlinarith [norm_nonneg x,norm_nonneg (!₂[face θ x,tangent θ x] : Plane)]

def coords (θ : ℝ) (x : Plane) : ℝ × ℝ := (face θ x,tangent θ x)

theorem coords_volume (θ : ℝ) : MeasurePreserving (coords θ) volume volume := by
  let e := LinearIsometryEquiv.ofSurjective (frame θ)
    (LinearMap.surjective_of_injective (f:=(frame θ).toLinearMap) (frame θ).injective)
  exact (volume_preserving_finTwoArrow ℝ).comp
    ((PiLp.volume_preserving_ofLp (Fin 2)).comp e.measurePreserving)

def wedge (d u v : ℝ) : Set (ℝ × ℝ) :=
  {z | z.1 ∈ Ioc 0 d ∧ z.2 ∈ Icc (z.1/d * (-u)) (z.1/d*v)}

lemma wedge_measurable (d u v : ℝ) : MeasurableSet (wedge d u v) := by
  have h₁ : Continuous (fun z : ℝ × ℝ => z.1/d * (-u)) := by fun_prop
  have h₂ : Continuous (fun z : ℝ × ℝ => z.1/d * v) := by fun_prop
  exact (measurable_fst measurableSet_Ioc).inter
    ((measurableSet_le h₁.measurable measurable_snd).inter
      (measurableSet_le measurable_snd h₂.measurable))

lemma wedge_volume {d u v : ℝ} (hd : 0 < d) (hw : 0 ≤ u+v) :
    volume (wedge d u v) = ENNReal.ofReal (d*(u+v)/2) := by
  let g := (Ioc 0 d).indicator (fun x => x * ((u+v)/d))
  have hi : Integrable g volume := by
    unfold g
    rw [integrable_indicator_iff measurableSet_Ioc]
    exact ((continuous_id.mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_Icc (a:=0) (b:=d))).mono_set Ioc_subset_Icc_self
  have hn : 0 ≤ᵐ[volume] g := by
    filter_upwards with x
    by_cases hx : x ∈ Ioc 0 d
    · simp only [g,indicator_of_mem hx,Pi.zero_apply]
      exact mul_nonneg hx.1.le (div_nonneg hw hd.le)
    simp [g,hx]
  have he : (∫ x, g x) = d*(u+v)/2 := by
    unfold g
    rw [integral_indicator measurableSet_Ioc,integral_mul_const,
      ← intervalIntegral.integral_of_le hd.le,integral_id]
    field_simp
    ring
  rw [Measure.volume_eq_prod,Measure.prod_apply (wedge_measurable _ _ _),← he,
    ofReal_integral_eq_lintegral_ofReal hi hn]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ Ioc 0 d
  · have heq : Prod.mk x ⁻¹' wedge d u v = Icc (x/d * (-u)) (x/d*v) := by
      ext y
      simp only [wedge,mem_preimage,mem_setOf_eq,hx,true_and]
    rw [heq,Real.volume_Icc]
    unfold g
    rw [indicator_of_mem hx]
    congr 1
    ring
  · have heq : Prod.mk x ⁻¹' wedge d u v = ∅ := by
      ext y
      simp only [wedge,mem_preimage,mem_setOf_eq,hx,false_and,notMem_empty]
    simp [heq,g,hx]

end Polygon.CornerRate
