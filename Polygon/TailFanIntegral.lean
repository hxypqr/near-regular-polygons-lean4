import Polygon.TailFanMap
import Polygon.TailFanChange

/-! Change of variables on one moving triangle. -/
noncomputable section
namespace Polygon.Tail.Fan
open OrbitMark Physical MeasureTheory Filter Topology Set

variable {n : ℕ} [NeZero n]

def moved (p : space n) (i : Fin n) : Set Plane :=
  convexHull ℝ {0, vertex n i + read i p, vertex n (i+1) + read (i+1) p}

lemma image (hn : 3 ≤ n) (p : space n) (i : Fin n) :
    forward p i '' cell i = moved p i := by
  rw [cell,LinearMap.image_convexHull]
  simp only [moved,image_insert_eq,image_singleton,map_zero,left_ray hn,right_ray hn]

lemma determinant (p : space n) (i : Fin n) : LinearMap.det (forward p i) = jac p i := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis,forward,jac]

lemma positive : ∀ᶠ p in 𝓝 (0 : space n), ∀ i : Fin n, 0 < jac p i := by
  apply eventually_all.mpr
  intro i
  have hc : Continuous (fun p => jac p i) := by unfold jac;fun_prop
  exact hc.continuousAt.eventually (lt_mem_nhds (show 0 < jac 0 i by simp [jac]))

lemma substitution (hn : 3 ≤ n) {p : space n} {i : Fin n} (h : 0 < jac p i)
    (g : Plane → ℝ) :
    ∫ x in moved p i, g x = jac p i * ∫ x in cell i, g (forward p i x) := by
  have hs : MeasurableSet (cell i) :=
    ((show ({0,vertex n i,vertex n (i+1)} : Set Plane).Finite by simp).isCompact_convexHull ℝ).measurableSet
  let L := (forward p i).toContinuousLinearMap
  have hi : Function.Injective (forward p i) :=
    ((forward p i).equivOfDetNeZero (by rw [determinant];exact h.ne')).injective
  rw [← image hn]
  have h' := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure Plane) hs
    (fun x _ => L.hasFDerivAt.hasFDerivWithinAt (s:=cell i) (x:=x)) hi.injOn g
  have hd : L.det = jac p i := determinant p i
  simp only [hd,abs_of_pos h,smul_eq_mul,integral_const_mul] at h'
  exact h'

end Polygon.Tail.Fan
