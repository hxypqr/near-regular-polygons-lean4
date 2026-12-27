import Polygon.OrbitShearAxes
/-! From nested winding data to a physical displacement and its
arithmetic length polynomial, for both arms in the construction. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing
open Compression (Target)
variable {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module ℝ V]
variable {chord : Bool} {j : Fin n} {W : Word V}

/-- The signed crossing widths of the original path equal its
transverse displacement in each cylinder decomposition. -/
structure Wind (chord : Bool) (j : Fin n) (W : Word V) : Prop where
  base : W.wind (0,0) = 1
  crossings : Nested n (axis chord j) (innerAxis chord j) W
    (transverse (axis chord j) (vertex n (stop chord j) - vertex n j))
    (transverse (innerAxis chord j) (vertex n (stop chord j) - vertex n j))

def vector (chord : Bool) (j : Fin n) (a b : ℕ) :=
  outerY n chord a b • axis chord j - X n chord b • J (axis chord j)

lemma vector_square (hn : 5 ≤ n) (chord : Bool) (j : Fin n) (a b : ℕ) :
    ‖vector chord j a b‖ ^ 2 = X n chord b ^ 2 + outerY n chord a b ^ 2 := by
  rw [vector,norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,
    real_inner_smul_right,real_inner_comm,J_inner_self,J_norm,axis_unit hn,
    mul_one,mul_one,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs]
  ring

theorem Wind.eval (hn : 5 ≤ n) (h : Wind chord j W) (a b : ℕ) :
    vertex n (stop chord j) + (W.eval (a,b)).v - vertex n j = vector chord j a b := by
  have hb := W.eval_wind (0,0)
  simp only [h.base,Int.cast_zero] at hb
  have hz : (W.eval (0,0)).v = 0 := by rw [hb]; rfl
  have hs := h.crossings.displacement a b
  have hi := turn_transverse (tilt n chord) (axis_unit hn chord j)
  have h₀ : transverse (axis chord j) (q n chord • axis chord j) = 0 := by
    rw [transverse,real_inner_smul_right,inner_neg_left,J_inner_self,neg_zero,mul_zero]
  have h₁ : transverse (innerAxis chord j) (q n chord • axis chord j) =
      q n chord * sin (tilt n chord) := by
    rw [transverse,real_inner_smul_right]
    exact congrArg (q n chord * ·) hi.2
  rw [hz,endpoints hn,h₀,h₁,innerAxis,hi.1] at hs
  obtain ⟨hx,hy⟩ := shear_xy hn chord b
  rw [add_sub_right_comm,endpoints hn,hs,vector,outerY,hx,hy,turn,rot_apply]
  module

theorem Wind.travel (hn : 5 ≤ n) (h : Wind chord j W)
    {H : Segment V → ℝ → Plane ≃ᵢ Plane} {x : V} (hc : W.compatible H x) (a b : ℕ) :
    W.travel H (a,b) 0 (vertex n (stop chord j)) - vertex n j = vector chord j a b := by
  rw [(W.develops H hc (a,b)).base]
  simp only [Int.cast_natCast]
  exact h.eval hn a b

theorem Wind.length_sq (hn : 5 ≤ n) (h : Wind chord j W)
    {H : Segment V → ℝ → Plane ≃ᵢ Plane} {x : V} (hc : W.compatible H x)
    {U : Target n} {b : ℕ} (hu : Matches chord b U) (a : ℕ) :
    ‖W.travel H (a,b) 0 (vertex n (stop chord j)) - vertex n j‖ ^ 2 = U.P (↑(2*n*a : ℕ)) := by
  rw [h.travel hn hc,vector_square hn,hu.value]

/-- The folded side may start in the reflected tile. This does not
change the distance of the developed endpoints. -/
theorem Wind.leg (hn : 5 ≤ n) (h : Wind chord j W)
    {H : Segment V → ℝ → Plane ≃ᵢ Plane} {x : V} (hc : W.compatible H x)
    {a b : ℕ} (p : Leg n) (g : Plane ≃ᵢ Plane)
    (hs : point p.start 0 = g (vertex n j))
    (he : unfolded p.finish p.word 0 = g (W.travel H (a,b) 0 (vertex n (stop chord j)))) :
    p.length 0 ^ 2 = X n chord b ^ 2 + outerY n chord a b ^ 2 := by
  rw [Leg.length,← dist_eq_norm,hs,he,g.dist_eq,dist_eq_norm,h.travel hn hc,vector_square hn]

end Polygon.Transfer.Shear
