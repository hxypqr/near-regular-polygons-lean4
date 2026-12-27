import Polygon.OrbitShearAtlasSymmetry

/-! Undoing the twists of an aligned subchain. Every positive
fraction of the target vector which is itself a straight displacement
pulls back to a vertical length of at least one. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
variable {n b k : ℕ} {chord : Bool} {U : Target n}

lemma vertical_lower (hn : 5 ≤ n) {y : ℝ} (hy : 0 < y) (h : Vertical n y) :
    1 ≤ y := by
  obtain ⟨m,hm⟩ := h
  have hj : ∃ j ∈ Finset.Ico 1 n, 0 < m j := by
    by_contra! hh
    have he : y = 0 := hm.trans (Finset.sum_eq_zero (fun j hj => by
      simp [Nat.eq_zero_of_le_zero (hh j hj)]))
    exact hy.ne' he
  obtain ⟨j,hj,hj'⟩ := hj
  have hq (i : ℕ) (hi : i ∈ Finset.Ico 1 n) : 1 ≤ Unfolding.chord (π/n) i := by
    rw [← u_val hn]
    exact at_least_one hn (Finset.mem_Ico.mp hi).1 (Finset.mem_Ico.mp hi).2
  rw [hm]
  refine le_trans ?_ (Finset.single_le_sum (f := fun i =>
    (m i : ℝ)*Unfolding.chord (π/n) i) (fun i hi =>
      mul_nonneg (by positivity) (zero_le_one.trans (hq i hi))) hj)
  exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hj') (hq j hj)

lemma short (hn : 5 ≤ n) (chord : Bool) : 0 < q n chord ∧ q n chord < 2 := by
  cases chord with
  | false => norm_num [q]
  | true =>
    simp only [q,if_true]
    have hc : cos (Twist.angle n) < 1 := by
      nlinarith [sin_sq_add_cos_sq (Twist.angle n),sq_pos_of_pos (Twist.trig_pos hn).1]
    constructor
    · exact mul_pos (by norm_num) (Twist.trig_pos hn).2.1
    · linarith

namespace Atlas
variable {D : Atlas n} {x y d : ℝ}

lemma lower (hn : 5 ≤ n) (hR : D.Reflects) (hm : Matches chord b U)
    (hc : congruent U x y k) (hd : 0 < d) (h : D.has (d*x) (d*y)) :
    1 ≤ d*q n chord := by
  obtain ⟨j,hx,hy⟩ := hc
  have hr : D.has (d*rotX n j x y) (d*rotY n j x y) := by
    convert D.rotate h j using 1 <;> simp only [rotX,rotY] <;> ring
  have hu := signs (u := d*U.x) (v := d*U.vert k) hn hR hr
    (by rw [abs_mul,hx,abs_mul]) (by rw [abs_mul,hy,abs_mul])
  have hv : D.has (d*X n chord b) (d*Y n chord b) := by
    have ht := undo_twists hu k
    rw [Target.vert,hm.1,hm.2.1,hm.2.2] at ht
    convert ht using 1
    ring
  have hz : D.has 0 (d*q n chord) := by
    apply to_vertical hR (tilted hR chord) _ (2*n*b)
    obtain ⟨ha,hb⟩ := shear_xy hn chord b
    rw [ha,hb] at hv
    convert hv using 1 <;>
      simp only [OrbitMark.Closing.scale,Twist.c,Twist.angle] <;> push_cast <;> ring
  have hp := mul_pos hd (short hn chord).1
  exact vertical_lower hn hp (D.vertical hz hp)

end Atlas
end Polygon.Transfer.Shear.Axis
