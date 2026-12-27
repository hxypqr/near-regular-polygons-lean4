import Polygon.OrbitShearRecutCharting
import Polygon.OrbitShearCoreSpan

/-! # Reference trapezoids cut from the actual regular polygon -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.RegularTiles
open Real OrbitMark Core
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

/-- Vertical unit vector from vertex i towards vertex i+j. -/
def up (i : Fin n) (j : ℕ) := turn (((j:ℝ)-1)*(π/n)) (side i)

/-- The widening room starts at the chord with endpoints i and i+j. -/
def base (i : Fin n) (j : ℕ) : Room :=
  ⟨vertex n i + half n j false • up i j,J (up i j),up i j⟩

lemma up_norm (hn : 5 ≤ n) (i : Fin n) (j : ℕ) : ‖up i j‖ = 1 := by
  rw [up,turn_norm,side_unit (by omega)]

lemma up_next (hn : 5 ≤ n) (i : Fin n) (j : ℕ) :
    up (i-1) (j+2) = up i j := by
  have he := side_next hn (i-1)
  rw [sub_add_cancel] at he
  rw [up,up,he,turn_comp]
  unfold Twist.angle
  push_cast
  congr 1
  ring

lemma up_chord (hn : 5 ≤ n) (i : Fin n) (j : ℕ) :
    vertex n (i+(j:Fin n)) - vertex n i = height n j • up i j := by
  induction j with
  | zero => simp [height,Unfolding.chord]
  | succ j ih =>
    let t := π/n
    have hp : sin t ≠ 0 := (Unfolding.sin_pos (by omega)).ne'
    have he := chord_step hp j (turn (-t) (side i))
    rw [turn_comp,turn_comp,turn_comp] at he
    have h₁ : ((j+1:ℕ):ℝ)*t + -t = (((j+1:ℕ):ℝ)-1)*t := by ring
    have h₂ : (j:ℝ)*t + -t = ((j:ℝ)-1)*t := by ring
    have h₃ : (2*(j:ℝ)+1)*t + -t = 2*j*t := by ring
    rw [h₁,h₂,h₃] at he
    change vertex n _ - _ = Unfolding.chord t (j+1) • turn (_*t) _
    rw [he]
    change vertex n _ - _ = height n j • up i j + turn (2*j*Twist.angle n) _
    rw [← ih,← side_n hn,Nat.cast_succ,← add_assoc,side]
    abel

lemma bottom_step (hn : 5 ≤ n) (i : Fin n) (j : ℕ) :
    vertex n (i-1) = vertex n i + width n j • J (up i j) +
      (half n j false-half n j true) • up i j := by
  have he : side (i-1) = turn (-(((j:ℝ)+1)*(π/n))) (up i j) := by
    have ht := side_next hn (i-1)
    rw [sub_add_cancel] at ht
    rw [up,ht,turn_comp,turn_comp]
    unfold Twist.angle
    rw [show -(((j:ℝ)+1)*(π/n)) + ((j:ℝ)-1)*(π/n)+2*(π/n) = 0 by ring]
    simp [turn,rot_apply]
  have hh : half n j false - half n j true = -cos (((j:ℝ)+1)*(π/n)) := by
    rw [← side_height hn]
    change height n j/2 - height n (j+2)/2 = _
    ring
  rw [side,sub_add_cancel,turn,rot_apply,sin_neg,cos_neg] at he
  rw [hh,width]
  linear_combination (norm := module) -he

lemma base_left (hn : 5 ≤ n) (i : Fin n) (j : ℕ) :
    (base i j).locate 0 (-half n j false) = vertex n i ∧
    (base i j).locate 0 (half n j false) = vertex n (i+(j:Fin n)) := by
  simp only [base,Room.locate,zero_smul,add_zero]
  constructor
  · module
  have he := up_chord hn i j
  change vertex n i + (height n j/2) • up i j + (height n j/2) • up i j = _
  linear_combination (norm := module) -he

lemma base_next (hn : 5 ≤ n) (i : Fin n) (j : ℕ) :
    (base i j).o + width n j • (base i j).X = (base (i-1) (j+2)).o := by
  have he : half n (j+2) false = half n j true := rfl
  simp only [base,up_next hn,he]
  rw [bottom_step hn i j]
  module

lemma base_right (hn : 5 ≤ n) (i : Fin n) (j : ℕ) :
    (base i j).locate (width n j) (-half n j true) = vertex n (i-1) ∧
    (base i j).locate (width n j) (half n j true) = vertex n (i+(j:Fin n)+1) := by
  have he := base_left hn (i-1) (j+2)
  have h₁ : i-1 + ((j+2:ℕ):Fin n) = i+(j:Fin n)+1 := by push_cast;ring
  rw [h₁] at he
  have h₂ : (base (i-1) (j+2)).Y = (base i j).Y := up_next hn _ _
  simp only [Room.locate,zero_smul,add_zero,h₂] at he
  rw [Room.locate,Room.locate,base_next hn]
  exact he

end Polygon.Transfer.Shear.Axis.Strips.RegularTiles

