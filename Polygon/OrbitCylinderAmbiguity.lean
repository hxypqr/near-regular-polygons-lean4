import Polygon.OrbitCylinderBearing

/-! # The angular ambiguity after isolation is an integral multiple of π/n -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real OrbitMark Compression
variable {n : ℕ} [NeZero n]

lemma angular_ambiguity {L φ t : ℝ} (hl : 0 < L) {j : ℕ}
    (he : |rotX n j (dx φ L) (dy φ L)| = |dx t L|) :
    ∃ k : ℤ, φ = k * (π/n) + t ∨ φ = k * (π/n) - t := by
  rw [(rotate_components j φ L).1,dx,dx,abs_mul,abs_mul] at he
  have ha := mul_left_cancel₀ (abs_ne_zero.mpr (neg_ne_zero.mpr hl.ne')) he
  have hs := congrArg (fun x : ℝ => x^2) ha
  simp only [sq_abs] at hs
  have hc : cos (2*(φ+j*(π/n))) = cos (2*t) := by
    rw [cos_two_mul',cos_two_mul',hs]
    linarith [sin_sq_add_cos_sq (φ+j*(π/n)), sin_sq_add_cos_sq t]
  obtain ⟨k,hk⟩ := Real.cos_eq_cos_iff.mp hc.symm
  refine ⟨k*n-j,?_⟩
  have ht : (((k*n-(j:ℤ)):ℤ):ℝ) * (π/n) = k*π - j*(π/n) := by
    have hn : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    push_cast
    field_simp
  rw [ht]
  rcases hk with h|h
  · left; linarith
  · right; linarith

namespace Atlas
variable {D : Atlas n} {V : Target n}

theorem isolated_bearing {p : Piece n} {a : ℕ} {L t : ℝ}
    (hl : 0 < L) (hp : p.len = L) (hx : V.x = dx t L)
    (h : SingleCopy (D.edgePictures.copies V a) p) :
    p.rest = [] ∧ ∃ k : ℤ, bearing p.start = k * (π/n) + t ∨
      bearing p.start = k * (π/n) - t := by
  obtain ⟨hr,_,j,hj,_⟩ := h
  have he : (Piece.single p.start).len = L := by
    rw [Piece.single_len]
    simpa [Piece.len,total,hr] using hp
  change |rotX n j (dx (bearing p.start) (Piece.single p.start).len)
    (dy (bearing p.start) (Piece.single p.start).len)| = |V.x| at hj
  rw [hx,he] at hj
  exact ⟨hr,angular_ambiguity hl hj⟩

end Atlas
end Polygon.Transfer.Shear.Axis

