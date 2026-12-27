import Polygon.OrbitEdgeFirst
import Polygon.OrbitEdgeAlternating

/-! # The length of the span-two closing chord

The absolute length has scale 2 cos(π/n). Its relative first
variation is the chord covector in the mirror argument.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Module Real

variable {n : ℕ} [NeZero n]

theorem side_frame (hn : 3 ≤ n) :
    let a := side (0:Fin n)
    let b := side (1:Fin n)
    inner ℝ a b = cos (angle (1:Fin n)) ∧
    inner ℝ (J a) b = sin (angle (1:Fin n)) ∧
    inner ℝ a (J b) = -sin (angle (1:Fin n)) := by
  have h : side (1:Fin n) = shift (1:Fin n) (side (0:Fin n)) := by rw [shifted_side,add_zero]
  dsimp only
  rw [h,shift,rotation_apply,rot_apply,map_add,map_smul,map_smul,J_sq]
  have hx (u : Plane) : inner ℝ u (J u) = 0 := by rw [real_inner_comm,J_inner_self]
  simp [inner_add_right,inner_smul_right,side_unit hn,
    J_inner_self,J_norm,hx]

def chordVector (n : ℕ) [NeZero n] := side (0:Fin n) + side (1:Fin n)

def chordDelta (n : ℕ) [NeZero n] := delta (0:Fin n) + delta 1

def movedChord (x : space n) :=
  (vertex n (1+1) + read (1+1) x) - (vertex n 0 + read 0 x)

theorem movedChord_eq (x : space n) :
    movedChord x = movedSide 0 x + movedSide 1 x := by
  simp only [movedChord,movedSide,zero_add]
  abel

theorem chordVector_norm (hn : 3 ≤ n) : ‖chordVector n‖ = 2*cos (π/n) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (by norm_num) (cos_half_pos hn).le)).mp
  rw [chordVector,norm_add_sq_real,side_unit hn,side_unit hn,(side_frame hn).1,
    turn_angle hn,cos_two_mul]
  ring

theorem chord_inner (hn : 3 ≤ n) (x : space n) :
    inner ℝ (chordVector n) (chordDelta n x) =
      (2*cos (π/n))^2 * (mirrorEdges hn).chord x := by
  have h₀ : posIdx (0:ZMod n) = 0 := by simp [posIdx]
  have h₁ : posIdx (1:ZMod n) = 1 := by simp [posIdx]
  have he : (mirrorEdges hn).chord x =
      1/2 * (lengthDiff 0 x + lengthDiff 1 x) +
      tan (π/n)/2 * (angleDiff 0 x - angleDiff 1 x) := by
    change 1/2 * (lengthDiff (posIdx (0:ZMod n)) x + lengthDiff (posIdx (1:ZMod n)) x) +
      tan (π/n)/2 * (angleDiff (posIdx (0:ZMod n)) x - angleDiff (posIdx (1:ZMod n)) x) = _
    rw [h₀,h₁]
  rw [he,chordDelta,_root_.add_apply,← delta_resolve hn,← delta_resolve hn,
    chordVector]
  obtain ⟨h,h',h''⟩ := side_frame hn
  have hx (u : Plane) : inner ℝ u (J u) = 0 := by rw [real_inner_comm,J_inner_self]
  have hb := real_inner_comm (side (0:Fin n)) (side (1:Fin n))
  have hb' := real_inner_comm (J (side (0:Fin n))) (side (1:Fin n))
  simp only [inner_add_right,inner_smul_right,inner_add_left,hx,real_inner_self_eq_norm_sq,
    side_unit hn,hb,hb',h,h',h'']
  rw [(turn_tan hn).1,turn_angle hn,cos_two_mul]
  ring

def chordDiff (n : ℕ) [NeZero n] : space n →L[ℝ] ℝ :=
  ((1:ℝ)/2) • (lengthDiff 0 + lengthDiff 1) +
    (tan (π/n)/2) • (angleDiff 0 - angleDiff 1)

theorem chordDiff_apply (hn : 3 ≤ n) (x : space n) :
    chordDiff n x = (mirrorEdges hn).chord x := by
  have h₀ : posIdx (0:ZMod n) = 0 := by simp [posIdx]
  have h₁ : posIdx (1:ZMod n) = 1 := by simp [posIdx]
  change _ = 1/2 * (lengthDiff (posIdx (0:ZMod n)) x + lengthDiff (posIdx (1:ZMod n)) x) +
      tan (π/n)/2 * (angleDiff (posIdx (0:ZMod n)) x - angleDiff (posIdx (1:ZMod n)) x)
  rw [h₀,h₁]
  rfl

set_option maxHeartbeats 800000 in
theorem chord_first (hn : 3 ≤ n) :
    HasFDerivAt (fun x : space n => ‖movedChord x‖)
      ((2*cos (π/n)) • chordDiff n) 0 := by
  have hd : HasFDerivAt (movedChord (n:=n)) (chordDelta n) 0 := by
    rw [funext movedChord_eq]
    exact (movedSide_first 0).add (movedSide_first 1)
  have hz : movedChord (0:space n) = chordVector n := by
    rw [movedChord_eq,movedSide_zero,movedSide_zero,chordVector]
  have hn' : 2*cos (π/n) ≠ 0 := (mul_pos (by norm_num) (cos_half_pos hn)).ne'
  have h := norm_first hd (by rw [hz,chordVector_norm hn];exact hn')
  rw [hz,chordVector_norm hn] at h
  have he : (2*cos (π/n)) • chordDiff n =
      (2*cos (π/n))⁻¹ • (innerSL ℝ (chordVector n)).comp (chordDelta n) := by
    ext x
    change 2*cos (π/n) * chordDiff n x =
      (2*cos (π/n))⁻¹ * inner ℝ (chordVector n) (chordDelta n x)
    rw [chordDiff_apply hn,chord_inner hn]
    field_simp
  rw [he]
  exact h

end OrbitMark
end Polygon
