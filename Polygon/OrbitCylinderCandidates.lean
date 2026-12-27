import Polygon.OrbitCylinderProng

/-! # Recovering lengths and a finite list of angles from the isolated copies -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Axis Compression
variable {n m : ℕ} [NeZero n]

theorem Axis.Pictures.copy_square {D : Atlas n} {A : Piece n → Prop}
    (P : Pictures D A) {U : Target n} {k : ℕ} {M : Leg n} (h : P.copies U k M) :
    M.length 0 ^ 2 = U.P k := by
  obtain ⟨hp,j,hx,hy⟩ := h
  have he := P.metric _ hp
  rw [Piece.single_len] at he
  rw [← he, ← rotation_norm n j, Target.P]
  have ha := congrArg (fun u : ℝ => u^2) hx
  have hb := congrArg (fun u : ℝ => u^2) hy
  simp only [sq_abs] at ha hb
  rw [ha,hb]

namespace Core.Layout
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)

theorem copy_length (i : Fin m) {a : ℕ} (ha : 0 < a) {M : Leg n}
    (h : (T.sample h₅ h₆ i).copies a M) :
    M.length 0 = (T.sample h₅ h₆ i).len a := by
  let L := T.sample h₅ h₆ i
  have hh : (canonical h₅).edgePictures.copies (T.target i) (2*n*a) M := h
  have he := (canonical h₅).edgePictures.copy_square hh
  rw [(T.matched i).value a] at he
  have h₁ : M.length 0 ^ 2 = L.len a ^ 2 :=
    he.trans ((L.fits _ ha).square h₅ L.winding).symm
  exact (sq_eq_sq₀ (show 0 ≤ M.length 0 from norm_nonneg _) (L.root h₅ a).1.le).mp h₁

theorem copy_angles (i : Fin m) {a : ℕ} (ha : 0 < a) {M : Leg n}
    (hi : (T.sample h₅ h₆ i).isolated a)
    (h : (T.sample h₅ h₆ i).copies a M) :
    ∃ k : Fin (n+1), bearing M = k.val * (π/n) + (T.sample h₅ h₆ i).angleAt a ∨
      bearing M = k.val * (π/n) - (T.sample h₅ h₆ i).angleAt a := by
  have hh : (canonical h₅).edgePictures.copies (T.target i) (2*n*a) M := h
  have hs := T.possible_bearing h₅ h₆ i ha hi hh.1
    ((Piece.single_len M).trans (T.copy_length h₅ h₆ i ha h))
  exact bearing_index ⟨InnerProductGeometry.angle_nonneg ..,InnerProductGeometry.angle_le_pi ..⟩
    (shiftAngle_range h₅ ha (T.pos i) (T.chord i)) hs.2

end Core.Layout
end Polygon.Transfer.Shear

