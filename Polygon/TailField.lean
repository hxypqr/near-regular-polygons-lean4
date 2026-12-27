import Polygon.GapCut

/-! Bounded continuous operator profiles on two lines. -/
noncomputable section
namespace Polygon.Tail

abbrev OpField (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] :=
  BoundedContinuousFunction (Bool × ℝ) (F →L[ℂ] F)

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

def value (q : Bool) (s : ℝ) : OpField F →ₐ[ℂ] (F →L[ℂ] F) where
  toFun f := f (q,s)
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

theorem field_unit (f : OpField F) (M : ℝ)
    (h : ∀ p, IsUnit (f p) ∧ ‖Ring.inverse (f p)‖ ≤ M) : IsUnit f := by
  have hc : Continuous (fun p => Ring.inverse (f p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hh : ContinuousAt Ring.inverse (f p) :=
      NormedRing.inverse_continuousAt (h p).1.unit
    exact hh.comp f.continuous.continuousAt
  let g : OpField F := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p => Ring.inverse (f p)) hc M (fun p => (h p).2)
  have hr : f*g = 1 := BoundedContinuousFunction.ext fun p =>
    Ring.mul_inverse_cancel _ (h p).1
  have hl : g*f = 1 := BoundedContinuousFunction.ext fun p =>
    Ring.inverse_mul_cancel _ (h p).1
  exact (⟨f,g,hr,hl⟩ : (OpField F)ˣ).isUnit

end Polygon.Tail
