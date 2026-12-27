import Polygon.OrbitShearOrbitAtlas

/-! # Both actual double-shear displacements in the canonical atlas -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real OrbitMark.Closing
variable {n a b : ℕ} {D : Atlas n}

theorem Atlas.from_vertical (hR : D.Reflects) {θ : ℝ} (hθ : D.AxisTurn θ)
    {s : ℝ} (hs : D.has 0 s) (k : ℕ) :
    D.has (s*(k*Twist.c n*sin θ^2)) (s*(1-k*Twist.c n*sin θ*cos θ)) := by
  have h₀ : D.has (s*sin θ) (s*cos θ) := by
    convert Atlas.negative hR hθ hs using 1 <;> rw [cos_neg,sin_neg] <;> ring
  have h₁ := Atlas.undo_twists h₀ k
  convert hθ h₁ using 1
  · ring
  · linear_combination -s * sin_sq_add_cos_sq θ

theorem canonical_seed (hn : 5 ≤ n) (c : Bool) : (canonical hn).has 0 (q n c) := by
  cases c
  · have h := canonical_chord hn (by decide : 0 < 1) (by omega)
    rw [← Compression.u_val hn,Compression.u_one hn] at h
    exact h
  · have h := canonical_chord hn (by decide : 0 < 2) (by omega)
    rw [← Compression.u_val hn,Compression.u_two hn] at h
    exact h

theorem canonical_inner (hn : 5 ≤ n) (c : Bool) (b : ℕ) :
    (canonical hn).has (X n c b) (Y n c b) := by
  have hr : (canonical hn).Reflects := canonical_reflects hn
  have h := Atlas.from_vertical hr (Atlas.tilted hr c) (canonical_seed hn c) (2*n*b)
  obtain ⟨hx,hy⟩ := shear_xy hn c b
  rw [hx,hy]
  convert h using 1 <;> simp only [scale,Twist.c,Twist.angle] <;> push_cast <;> ring

theorem canonical_double (hn : 5 ≤ n) (a b : ℕ) (c : Bool) :
    (canonical hn).has (X n c b) (outerY n c a b) := by
  have h := Atlas.twists (canonical_reflects hn) (canonical_inner hn c b) (2*n*a)
  unfold outerY
  convert h using 1
  simp only [scale,Twist.c,Twist.angle]
  push_cast
  ring

theorem canonical_target (hn : 5 ≤ n) (_ha : 0 < a) (_hb : 0 < b) (c : Bool) :
    (canonical hn).has (X n c b) (outerY n c a b) := canonical_double hn a b c

end Polygon.Transfer.Shear.Axis

