import Polygon.OrbitWordParamConeLineWall

/-! # Independent observation times for either leg of a direct double passage -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab

lemma planar_time (W : Slab) (D h p T T' : ℝ) :
    W.planar D h p T' = phase (p/h*(T-T')) * W.planar D h p T := by
  rw [planar_phase,planar_phase,←mul_assoc,←phase_add]
  congr 2
  ring

namespace Slice

def timed (W V : Slab) (f : Plane → ℂ) (T T' h : ℝ) (w : Foci) (y : Plane) :=
  f y * W.planar (dist y w.2.1) h (p₁ w) T * V.planar (dist y w.2.2.1) h (p₂ w) T'

lemma timed_eq (W V : Slab) (f : Plane → ℂ) (t T T' h : ℝ) (w : Foci) (y : Plane) :
    timed W V f T T' h w y =
      phase (p₁ w/h*(t-T)+p₂ w/h*(t-T')) * integrand W V f t h w y := by
  rw [timed,integrand,phase_add,W.planar_time _ h _ t T,V.planar_time _ h _ t T']
  ring

theorem norm_timed (W V : Slab) (f : Plane → ℂ) (t T T' h : ℝ) (w : Foci)
    {μ : Measure Plane} :
    ‖∫ y, timed W V f T T' h w y ∂μ‖ = ‖∫ y, integrand W V f t h w y ∂μ‖ := by
  simp_rw [timed_eq W V f t]
  rw [integral_const_mul,norm_mul,norm_phase,one_mul]

theorem norm_integrand (W V : Slab) (f : Plane → ℂ) (T T' h : ℝ) (w : Foci)
    {μ : Measure Plane} :
    ‖∫ y, f y * W.planar (dist y w.2.1) h (p₁ w) T *
      V.planar (dist y w.2.2.1) h (p₂ w) T' ∂μ‖ = ‖∫ y, integrand W V f T h w y ∂μ‖ :=
  norm_timed W V f T T T' h w

end Slice
end Slab


end Polygon.Transfer.NormalForm.Cone
