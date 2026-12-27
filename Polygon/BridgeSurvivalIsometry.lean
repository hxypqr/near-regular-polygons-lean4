import Polygon.BridgeFourDirection
import Polygon.OrbitAngleRotation
import Polygon.OrbitMarkDihedral
import Polygon.BridgePointKernel

/-! # Invariance of the pinned survival probability under the dihedral action -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Real Construction Erosion OrbitMark
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {n : ℕ} [NeZero n] {K : Body}

def Invariant (K : Body) (Q : Plane ≃ₗᵢ[ℝ] Plane) : Prop :=
  MapsTo Q (interior K.pts) (interior K.pts) ∧
  ∀ t : ℝ, ∀ x : Plane,
    standard.real (survives K t x x) = standard.real (survives K t (Q x) (Q x))

omit [NeZero n] in
lemma interior_map (hK : Regular n K) (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (hv : Q '' range (vertex n) = range (vertex n)) :
    Q ⁻¹' interior K.pts = interior K.pts := by
  have he : Q '' K.pts = K.pts := by
    rw [hK.2]
    change Q.toLinearEquiv.toLinearMap '' _ = _
    rw [LinearMap.image_convexHull]
    exact congrArg (convexHull ℝ) hv
  have hi : Q ⁻¹' interior K.pts = interior K.pts := by
    change Q.toHomeomorph ⁻¹' _ = _
    rw [Homeomorph.preimage_interior]
    exact congrArg interior (show Q ⁻¹' K.pts = K.pts from
      (congrArg (fun s => Q ⁻¹' s) he.symm).trans (preimage_image_eq _ Q.injective))
  exact hi

omit [NeZero n] in
lemma invariant_of_paths (hK : Regular n K) (Q : Plane ≃ₗᵢ[ℝ] Plane)
    (hv : Q '' range (vertex n) = range (vertex n))
    (P : Construction.Pair → Construction.Pair) (hp : MeasurePreserving P standard standard)
    (h : ∀ p u, planar (P p) u = Q (planar p u)) : Invariant K Q := by
  have hi := interior_map hK Q hv
  refine ⟨fun z hz => (Set.ext_iff.mp hi z).mpr hz,?_⟩
  intro t x
  have hm : MeasurableSet (survives K t (Q x) (Q x)) :=
    ((open_survives K t).preimage (continuous_const.prodMk continuous_id :
      Continuous fun p : Construction.Pair => ((Q x,Q x), p))).measurableSet
  have hp' : survives K t x x = P ⁻¹' survives K t (Q x) (Q x) := by
    ext p
    apply forall_congr'
    intro u
    have hpin : pin (planar (P p)) u = Q (pin (planar p) u) := by
      change planar (P p) u - u.val • planar (P p) endpoint =
        Q (planar p u - u.val • planar p endpoint)
      rw [h,h,map_sub,map_smul]
    rw [hpin,← map_sub Q,← map_smul Q,← map_add Q,← map_smul Q,← map_add Q]
    exact (show ∀ z : Plane, z ∈ interior K.pts ↔ Q z ∈ interior K.pts from
      fun z => (Set.ext_iff.mp hi z).symm) _
  rw [Measure.real_def,Measure.real_def,hp',hp.measure_preimage hm.nullMeasurableSet]

lemma invariant_shift (hK : Regular n K) (i : Fin n) : Invariant K (OrbitMark.shift i) := by
  refine invariant_of_paths hK _ ?_ (Angle.rotate (-OrbitMark.angle i))
    (Angle.rotation_preserving _) ?_
  · ext x
    constructor
    · rintro ⟨_,⟨j,rfl⟩,rfl⟩
      exact ⟨i+j,(shift_vertex i j).symm⟩
    · rintro ⟨j,rfl⟩
      exact ⟨_,⟨j-i,rfl⟩,by rw [shift_vertex]; congr 1; abel⟩
  · intro p u
    rw [OrbitMark.shift,OrbitMark.rotation_apply,rot_apply]
    ext j
    fin_cases j <;>
      simp [planar_apply,xy_zero,xy_one,Angle.rotate,ContinuousLinearMap.rotation_apply,
        J,Selection.turn]
    ring

lemma invariant_reflection (hK : Regular n K) : Invariant K reflection := by
  haveI := standardReal_spec.gaussian
  refine invariant_of_paths hK _ ?_ _
    ((MeasurePreserving.id standardReal).prod Hinge.Tent.FourBridge.neg_preserving) ?_
  · ext x
    constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩
      exact ⟨-i,(reflected_vertex i).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨_,⟨-i,rfl⟩,by rw [reflected_vertex,neg_neg]⟩
  · intro p u
    ext j
    fin_cases j <;> simp [reflection_apply,planar_apply,xy_zero,xy_one]

end Polygon.CornerRate.Kernel
