import Polygon.OrbitShearRecutStrip

/-! A vertex-to-vertex crossing of one strip is always in the canonical
atlas. Up to full turns, its vertical coordinate is either a signed
half-difference or a signed half-sum of the bounding chord lengths.
These are a rotated unit side and a rotated (j+1)-chord. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real
variable {n : ℕ}

lemma endpoint (A B u : ℝ) (b : Bool)
    (hu : |u| = (if b then B else A)/2) :
    ∃ k : ℤ, u + (if b then (A+B)/2 else 0) = A/2 + k*(A+B) ∨
      u + (if b then (A+B)/2 else 0) = -(A/2) + k*(A+B) := by
  have he := abs_eq (a := u) (show 0 ≤ (if b then B else A)/2 by rw [← hu];exact abs_nonneg _)
  cases b <;> simp only [Bool.false_eq_true,if_false,if_true] at hu he ⊢
  · refine ⟨0,?_⟩
    simpa using he.mp hu
  rcases he.mp hu with h|h
  · exact ⟨1,.inr (by rw [h,Int.cast_one];ring)⟩
  · exact ⟨0,.inl (by rw [h,Int.cast_zero];ring)⟩

lemma Cell.origin_vertex {C : Cell n} (h : C.begins) :
    ∃ k : ℤ, C.origin = height n C.j/2 + k*circumference n C.j ∨
             C.origin = -(height n C.j/2) + k*circumference n C.j := by
  apply endpoint (height n C.j) (height n (C.j+2)) C.u C.left
  simpa only [begins,start,apply_ite (height n)] using h

lemma Cell.dest_vertex {C : Cell n} (h : C.ends) :
    ∃ k : ℤ, C.dest = height n (C.j+2)/2 + k*circumference n C.j ∨
             C.dest = -(height n (C.j+2)/2) + k*circumference n C.j := by
  have he : circumference n C.j = height n (C.j+2) + height n C.j := add_comm _ _
  unfold Cell.dest
  rw [he]
  apply endpoint (height n (C.j+2)) (height n C.j) C.v C.right
  simpa only [ends,stop,apply_ite (height n)] using h

lemma side_height (hn : 5 ≤ n) (j : ℕ) :
    height n (j+2)/2 - height n j/2 = cos (((j:ℝ)+1)*(π/n)) := by
  have hs : sin (π/n) ≠ 0 := (Unfolding.sin_pos (by omega)).ne'
  let t := π/n
  have h₁ : (j:ℝ)*t = ((j:ℝ)+1)*t - t := by ring
  have h₂ : ((j:ℝ)+2)*t = ((j:ℝ)+1)*t + t := by ring
  unfold height Unfolding.chord
  push_cast
  rw [h₁,h₂,sin_sub,sin_add]
  unfold t
  field_simp
  ring

lemma canonical_side (hn : 5 ≤ n) (j : ℕ) :
    (canonical hn).has (width n j) (height n (j+2)/2 - height n j/2) := by
  have ha := canonical_chord hn (by decide : 0 < 1) (by omega)
  rw [← Compression.u_val hn,Compression.u_one hn] at ha
  rw [side_height hn]
  simpa [rotX,rotY,width] using canonical_reflects hn ((canonical hn).rotate ha (j+1))

lemma canonical_diagonal (hn : 5 ≤ n) {j : ℕ} (hj : j+2 ≤ n) :
    (canonical hn).has (width n j) (height n (j+2)/2 + height n j/2) := by
  have ha := canonical_chord hn (Nat.succ_pos j) (by omega)
  have he := canonical_reflects hn ((canonical hn).rotate ha 1)
  have hs : sin (π/n) ≠ 0 := (Unfolding.sin_pos (by omega)).ne'
  have hq : height n (j+2)/2 + height n j/2 =
      cos (π/n) * Unfolding.chord (π/n) (j+1) := by
    unfold height
    rw [Unfolding.chord_succ]
    ring
  rw [hq]
  simp only [rotX,rotY,Nat.cast_one,one_mul,mul_zero,zero_sub,neg_neg,zero_add] at he
  have h₀ : sin (π/n) * Unfolding.chord (π/n) (j+1) = width n j := by
    simp [Unfolding.chord,width]
    field_simp
  rwa [h₀] at he

end Polygon.Transfer.Shear.Axis.Strips

