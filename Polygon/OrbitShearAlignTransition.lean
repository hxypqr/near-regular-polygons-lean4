import Polygon.OrbitEdgeDevelopment

/-! # Realizing a normalized first-order isometry by a rotation and a translation -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing Real
variable {V : Type} [AddCommGroup V] [Module ℝ V]

def rigidStep (x : V) (A : Segment V) (t : ℝ) : Plane ≃ᵢ Plane :=
  (rotation (cos (t*A.α x)) (sin (t*A.α x)) (cos_sq_add_sin_sq _)).toIsometryEquiv.trans
    (IsometryEquiv.addRight (A.v + t • A.w x))

lemma rigidStep_apply (x : V) (A : Segment V) (t : ℝ) (p : Plane) :
    rigidStep x A t p = (cos (t*A.α x) • p + sin (t*A.α x) • J p) + (A.v + t • A.w x) := rfl

theorem rigidStep_develops (x : V) (A : Segment V) : Develops x A (rigidStep x A) := by
  constructor
  · intro p
    simp [rigidStep_apply]
  intro p v hp
  have ht := (hasDerivAt_id' (0:ℝ)).mul_const (A.α x)
  have hj : HasDerivAt (fun t => J (p t)) (J v) 0 :=
    J.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hp
  have he := ((ht.cos.smul hp).add (ht.sin.smul hj)).add
    (((hasDerivAt_id' (0:ℝ)).smul_const (A.w x)).const_add A.v)
  simp only [zero_mul,cos_zero,sin_zero,one_smul,one_mul,neg_zero,zero_smul,
    zero_add,add_zero] at he
  exact he

theorem rigidStep_compatible (x : V) (W : Word V) : W.compatible (rigidStep x) x := by
  induction W with
  | fixed A => exact rigidStep_develops x A
  | join A B h₁ h₂ => exact ⟨h₁,h₂⟩
  | loops m A h => exact h

end Polygon.Transfer.Shear.Order

