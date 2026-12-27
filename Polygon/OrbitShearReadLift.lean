import Polygon.OrbitShearRecutNormalize
import Polygon.OrbitShearReadArithmetic

/-! A wall crossing in the two-tile unfolding adds a signed half-period,
with the change of vertical origin included. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
variable {n j : ℕ} {a b : Bool} {x y d r s u v t : ℝ}

def center (n j : ℕ) (a : Bool) : ℝ := if a then circumference n j/2 else 0

def Lift (n j : ℕ) (a b : Bool) (u v h : ℝ) :=
  ∃ k : ℤ, u + center n j a + h = v + center n j b + k*circumference n j

lemma changed (n j : ℕ) (a : Bool) (hs : switch s) (r : ℝ) :
    Lift n j a (!a) (s*radius (half n j a) (half n j (!a)) r)
      (-s*radius (half n j (!a)) (half n j a) r) 0 := by
  have he := offset s (half n j a) (half n j (!a)) r
  rw [half_sum] at he
  cases a <;> rcases hs with rfl|rfl
  · exact ⟨0,by simp [center] at ⊢;simp at he;linarith⟩
  · exact ⟨-1,by simp [center] at ⊢;simp at he;linarith⟩
  · exact ⟨1,by simp [center] at ⊢;simp at he;linarith⟩
  · exact ⟨0,by simp [center] at ⊢;simp at he;linarith⟩

lemma Lift.join {c : Bool} {w z : ℝ} (ha : Lift n j a b u v t) (hb : Lift n j b c v w z) :
    Lift n j a c u w (t+z) := by
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  exact ⟨k+l,by push_cast;linarith⟩

lemma Lift.advance (n j : ℕ) (a : Bool) (u t : ℝ) : Lift n j a a u (u+t) t :=
  ⟨0,by push_cast;ring⟩

end Polygon.Transfer.Shear.Axis.Strips.Scan

