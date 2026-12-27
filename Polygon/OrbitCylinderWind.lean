import Polygon.OrbitCylinderJet

/-! # Choosing a nested side winding with the correct first-order strip -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

lemma literal_atom {l : List (Fin n)} (ht : Path.Translation l) :
    Path.literal (decoder n) (.fixed (Path.atom l)) := by
  classical
  have hs : ∃ k : List (Fin n), Path.Translation k ∧ Path.atom k = Path.atom l :=
    ⟨l,ht,rfl⟩
  rw [Path.literal]
  simp only [decoder,dif_pos hs]
  exact hs.choose_spec

omit [NeZero n] in
lemma outer_constant {e : Plane} {r : ℝ} {W : Word ↥(space n)}
    (h : Outer n e W r) (b : ℤ) : W.wind (0,b) = W.wind (0,0) := by
  induction h with
  | fixed => rfl
  | pass => simp [Word.wind]
  | join _ _ ih ig => rw [Word.wind,Word.wind,ih,ig]

lemma outer_for_strip (hn : 5 ≤ n) (i : Fin n) :
    Turns n (axis false i)
      (transverse (axis false i) ((n * circumference n 0) • innerAxis false i)) := by
  rw [transverse_core hn,tilt,if_neg (by decide : false ≠ true),sin_neg,circ_zero hn,
    mul_neg (2*cos (Twist.angle n)),neg_neg,
    show 2*cos (Twist.angle n)*sin (Twist.angle n) = width n 1 by
      rw [width_one,sin_two_mul];ring]
  have ho : Turns n (axis false i) (width n 1) := by
    simpa using (left_outer hn i).outer (by omega) true
  exact ho.mul n (by omega)

/-- A side word satisfying both the two shear balances and the polynomial
numerator condition, uniformly in the integer inner winding. -/
theorem printed_winding (hn : 5 ≤ n) (i : Fin n) :
    ∃ W : Word ↥(space n), Path.literal (decoder n) W ∧ Wind false i W ∧ Printed i W := by
  obtain ⟨U,hu,hz,he⟩ := outer_for_strip hn i
  let A := Path.atom (stairs i (2*n))
  let c := cross n 0 (by omega) false
  let V := Word.join U (.fixed A)
  have hv : A.v = c.distance • innerAxis false i := stairs_vector hn i
  have ho : Outer n (axis false i) V (transverse (axis false i) (c.distance • innerAxis false i)) :=
    by simpa [V,c,Crossing.distance,cross] using Outer.join he (Outer.fixed A)
  have hw : (V.eval (0,0)).v = c.distance • innerAxis false i := by
    have h' := V.eval_wind (0,0)
    simp only [Int.cast_zero] at h'
    rw [h']
    change ((U.wind (0,0))*A).v = _
    rw [hz,one_mul]
    exact hv
  refine ⟨.loops (0,-c.number) V, ⟨hu,literal_atom (stairs_translation hn i)⟩,
    ⟨by simp [Word.wind],?_⟩,?_⟩
  · have h₀ : transverse (axis false i) (q n false • axis false i) = 0 := by
      rw [transverse,real_inner_smul_right,inner_neg_left,J_inner_self,neg_zero,mul_zero]
    have h₁ : transverse (innerAxis false i) (q n false • axis false i) = c.shift := by
      rw [transverse,real_inner_smul_right]
      refine (congrArg (q n false * ·) (turn_transverse (tilt n false) (axis_unit hn false i)).2).trans ?_
      simp [q,tilt,c,cross,Crossing.shift,width_zero]
    rw [endpoints hn,h₀,h₁]
    exact .inner c ho hw
  · intro b
    have h : V.wind (0,b) = A := by
      rw [outer_constant ho]
      change U.wind (0,0)*A = A
      rw [hz,one_mul]
    rw [Word.wind,h,← zpow_natCast]
    congr 1
    simp [c,cross]

end Polygon.Transfer.Shear.Core

