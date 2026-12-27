import Polygon.OrbitCylinderSpec
import Polygon.OrbitCylinderExtend

/-! # The specialized first-variation formula for a side arm (Section 6) -/
noncomputable section
namespace Polygon.Transfer.Shear.Label
open OrbitMark OrbitMark.Closing Real
variable {n : ℕ} [NeZero n] {A : Piece n → Prop} {t : ℝ}

omit [NeZero n] in
lemma normalize_special (hn : 5 ≤ n) (ht : sin t ≠ 0) (hs : sin (π/n+t) ≠ 0) :
    (-sin t * special n t / sx n 1) * Mirror.radius (π/n) t = 1 := by
  have hc : cos (π/n) ≠ 0 := (cos_half_pos (show 3 ≤ n by omega)).ne'
  have hh : sin (π/n) ≠ 0 := (Unfolding.sin_pos (n := n) (by omega)).ne'
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [special_eq n ht, sx, turns, Twist.angle, sin_two_mul, Mirror.radius]
  have he (a b c d e : ℝ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
      (hd : d ≠ 0) (he : e ≠ 0) :
      (-a * (-4*b*c*d/a) / (2*b*1*(2*e*c))) * (e/d) = 1 := by
    field_simp
    ring
  rw [Nat.cast_one]
  exact he _ _ _ _ _ ht hn' hc hs hh

/-- The numerator identity on ordinary integer strips suffices. The exceptional
Fourier mode is included in the adjusted direction component. -/
theorem side_row (D : Label n A) (hn : 5 ≤ n) (h₃ : 3 ≤ n)
    (hc : D.chord = false) (hd : D.Strip h₃) (ht : sin t ≠ 0) (hs : sin (π/n+t) ≠ 0)
    (x : space n) :
    D.vary t (special n t) x =
      Mirror.side (π/n) ((mirrorEdges h₃).mean x)
        (fun i => (mirrorEdges h₃).centered i x)
        (fun i => (mirrorEdges h₃).adjusted i x) (ZMod.finEquiv n D.j) t := by
  rw [vary, if_neg (by simp [hc]), outer_zero hn, LinearMap.smul_apply, smul_eq_mul,
      D.extend_strip h₃ hd, Mirror.Cylinder.quadratic_side _ _ _
        (cos_half_pos h₃).ne' hs (specialization hn ht hs).2,
      ← mul_assoc, normalize_special hn ht hs, one_mul]

end Polygon.Transfer.Shear.Label

