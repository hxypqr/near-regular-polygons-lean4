import Polygon.BridgeAngularDensity
import Polygon.OrbitSectorRotation
import Polygon.OrbitSectorWindow

/-! # Reduction to a fixed meridian at the two endpoints -/
noncomputable section
namespace Polygon.Hinge.Tent.FourBridge.Spherical
open Set MeasureTheory Real Filter Topology Metric
open scoped RealInnerProductSpace Pointwise

open CornerRate Construction
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma inner_axis (x : Space) : ⟪axis,x⟫ = axial x := by
  rw [WithLp.prod_inner_apply]
  change inner ℝ (1:ℝ) (axial x) + inner ℝ (0:Plane) x.ofLp.2 = _
  simp

lemma meridian (u : Unit) : ∃ Q : Space ≃ₗᵢ[ℝ] Space,
    Q axis = axis ∧ Q u.val = point (latitude u) := by
  let v := point (latitude u)
  have he : ‖u.val‖ = ‖v‖ := (mem_sphere_zero_iff_norm.mp u.property).trans
    (point_norm (latitude_mem u)).symm
  let K := (ℝ ∙ (u.val-v))ᗮ
  have hmem : axis ∈ K := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left,inner_sub_right,inner_axis,inner_axis]
    exact sub_self _
  exact ⟨K.reflection,K.reflection_mem_subspace_eq_self hmem,Submodule.reflection_sub he⟩

def meridianValue (ε : ℝ) (I : Finset Time) (S : Time → Set ℝ) (x : ℝ) :=
  Radial.loops.real (Radial.events 1 (ε • axis) (ε • point x) I S)

lemma meridian_meas (ε : ℝ) (I : Finset Time) {S : Time → Set ℝ}
    (hm : ∀ t, MeasurableSet (S t)) : Measurable (meridianValue ε I S) :=
  (Radial.events_meas_right 1 _ I hm).comp (point_continuous.const_smul ε).measurable

lemma meridian_eq (ε : ℝ) (I : Finset Time) (hi : ∀ t ∈ I, t ∈ Ioo start finish)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) (u : Unit) :
    Radial.loops.real (Radial.events 1 (ε • axis) (ε • u.val) I S) =
      meridianValue ε I S (latitude u) := by
  obtain ⟨Q,h₁,h₂⟩ := meridian u
  rw [← Radial.rotation I hi one_pos _ _ hm Q,map_smul,map_smul,h₁,h₂]
  rfl

theorem sampled_surface {ε : ℝ} (he : 0 < ε)
    (I : Finset Time) (hi : ∀ t ∈ I, t ∈ Ioo start finish)
    {S : Time → Set ℝ} (hm : ∀ t, MeasurableSet (S t)) :
    ε*ε * (∫ u : Unit, Radial.g 1 (ε • axis - ε • u.val) *
      Radial.loops.real (Radial.events 1 (ε • axis) (ε • u.val) I S) ∂surface) =
    Scalar.g 1 (ε-ε) * ((1-exp (-2*ε^2)) * radialLaw.real (transverseHeight ε ⁻¹' window I S)) := by
  simp_rw [meridian_eq ε I hi hm]
  rw [weighted_integral he he one_pos (meridian_meas ε I hm),← Scalar.reflect,
    div_one,div_one,← sq,Real.sqrt_sq he.le,transverse_window ε I hm,
    show -2*ε*ε = -2*ε^2 by ring,mul_assoc]
  rfl

end Polygon.Hinge.Tent.FourBridge.Spherical
