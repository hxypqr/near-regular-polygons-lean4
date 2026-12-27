import Polygon.OrbitShearOrbitSector

/-! # Global rotation, reflection, and inverse-twist closure -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Fan
open Real
variable {n i : ℕ} {a b x y : ℝ}

lemma Has.rotate_one (hn : 5 ≤ n) (h : Has n x y) :
    Has n (rotX n 1 x y) (rotY n 1 x y) := by
  have aux (i) (hi : i < n) (a b) (hp : Pair n a b) :
      Has n (rotX n 1 (X n i a b) (Y n i a b)) (rotY n 1 (X n i a b) (Y n i a b)) := by
    cases i with
    | zero =>
      have h' := (has_sector (by omega : n-1 < n) hp).neg
      rw [(sector_last hn a b).1,(sector_last hn a b).2,neg_neg] at h'
      rw [(sector_zero n a b).1,(sector_zero n a b).2]
      convert h' using 1
      · simp only [rotX,Nat.cast_one,one_mul]; ring
      · simp only [rotY,Nat.cast_one,one_mul]
        linear_combination b*sin_sq_add_cos_sq (π/n)
    | succ i =>
      rw [(sector_rotate n i a b).1,(sector_rotate n i a b).2]
      exact has_sector (by omega) hp
  obtain ⟨i,hi,a,b,hp,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact aux i hi a b hp
  · convert (aux i hi a b hp).neg using 1
    · unfold rotX; ring
    · unfold rotY; ring

theorem Has.rotate (hn : 5 ≤ n) (h : Has n x y) (j : ℕ) :
    Has n (rotX n j x y) (rotY n j x y) := by
  induction j with
  | zero => simpa [rotX,rotY] using h
  | succ j ih =>
    have he := ih.rotate_one hn
    rw [ray_succ]
    convert he using 1
    · simp [rotX]
    · simp only [rotY,rotX,Nat.cast_add,Nat.cast_one,add_mul,one_mul,sin_add,cos_add]
      ring

lemma sector_axes (n i : ℕ) (a b : ℝ) :
    rotX n i (X n i a b) (Y n i a b) = sin (π/n)*b ∧
    rotY n i (X n i a b) (Y n i a b) = a + cos (π/n)*b := by
  simp only [rotX,rotY,X,Y,add_mul,one_mul,sin_add,cos_add]
  constructor
  · linear_combination sin (π/n)*b*sin_sq_add_cos_sq (i*(π/n))
  · linear_combination (a+cos (π/n)*b)*sin_sq_add_cos_sq (i*(π/n))

theorem twisted (hn : 5 ≤ n) (i : ℕ) (a b : ℝ) :
    X n 0 (p n i a b) (q n i a b) = X n i a b ∧
    Y n 0 (p n i a b) (q n i a b) = Y n i a b + Twist.c n * X n i a b := by
  have he := undo hn i (X n i a b) (Y n i a b + Twist.c n * X n i a b) a b
    (by rw [add_sub_cancel_right]; exact (sector_axes _ _ _ _).1)
    (by rw [add_sub_cancel_right]; exact (sector_axes _ _ _ _).2)
  rw [(sector_zero n _ _).1,(sector_zero n _ _).2]
  simp only [Compression.u_val hn] at he
  exact ⟨he.1.symm,he.2.symm⟩

lemma sector_untwist (hn : 5 ≤ n) (hi : i < n) (h : Pair n a b) :
    Has n (X n i a b) (Y n i a b - Twist.c n * X n i a b) := by
  by_cases hi' : i = 0
  · subst i
    cases h with
    | left h =>
      have e := has_sector (by omega : 0 < n) (Pair.left h)
      simpa [X] using e
    | @right b h =>
      have e := has_sector (by omega : n-1 < n) (Pair.left h)
      rw [(sector_last hn b 0).1,(sector_last hn b 0).2] at e
      rw [(sector_zero n 0 b).1,(sector_zero n 0 b).2]
      have hθ : sin (π/n) ≠ 0 := (Unfolding.sin_pos (by omega)).ne'
      convert e using 1
      rw [Twist.c,Twist.angle,cot_eq_cos_div_sin]
      field_simp
      ring
    | @step a b h j hj =>
      rw [(twisted hn j a b).1,(twisted hn j a b).2,add_sub_cancel_right]
      exact has_sector (by omega) h
  have he := has_sector (by omega : 0 < n)
    ((h.swap hn).step (n-(i+1)) (by omega))
  rw [(twisted hn _ _ _).1,(twisted hn _ _ _).2,
    (sector_flip hn hi a b).1,(sector_flip hn hi a b).2] at he
  have e := (he.reflect hn).neg
  rwa [neg_neg,neg_add,neg_neg,← sub_eq_add_neg] at e

theorem Has.untwist (hn : 5 ≤ n) (h : Has n x y) : Has n x (y-Twist.c n*x) := by
  obtain ⟨i,hi,a,b,hp,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · exact sector_untwist hn hi hp
  · convert (sector_untwist hn hi hp).neg using 1
    ring

end Polygon.Transfer.Shear.Axis.Fan

