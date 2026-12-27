import Polygon.OrbitShearReadDouble
import Polygon.OrbitCylinderReframe

/-! # A common forward half-plane selects a unique angular lift

Two rays in the forward half-plane, lifted within π of a third
forward ray, are themselves strictly less than π apart. This prevents
spurious changes of sheet at an initial reflection. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Sector
open Real OrbitMark
variable {n : ℕ} [NeZero n] {i : Fin n} {x : Plane} {a b c : ℝ}

def Forward (i : Fin n) (x : Plane) (t : ℝ) := 0 < inner ℝ x (turn t (side i))

lemma semicircle (ha : Forward i x a) (hb : Forward i x b) (hc : Forward i x c)
    (ha' : |a-c| < π) (hb' : |b-c| < π) : b-a < π := by
  by_contra! hh
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha'
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hb'
  have hs : sin (b-a) ≤ 0 := by
    have ht := sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ b-a-π by linarith) (by linarith)
    rw [sin_sub_pi] at ht
    exact neg_nonneg.mp ht
  have hm : 0 < sin (c-a) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hn : 0 < sin (b-c) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  unfold Forward at ha hb hc
  have he : sin (b-a)*inner ℝ x (turn c (side i)) =
      sin (b-c)*inner ℝ x (turn a (side i)) + sin (c-a)*inner ℝ x (turn b (side i)) := by
    simp only [sin_sub,turn,rot_apply,inner_add_right,real_inner_smul_right]
    ring
  exact (mul_nonpos_of_nonpos_of_nonneg hs hc.le).not_gt
    (he.symm ▸ add_pos (mul_pos hn ha) (mul_pos hm hb))

lemma change_base (ha : Forward i x a) (hb : Forward i x b) (hc : Forward i x c)
    (ha' : |a-c| < π) (hb' : |b-c| < π) : |a-b| < π :=
  abs_lt.mpr ⟨by linarith [semicircle ha hb hc ha' hb'],semicircle hb ha hc hb' ha'⟩

omit [NeZero n] in
lemma spread (hn : 5 ≤ n) (ha : a ∈ Set.Icc (0:ℝ) (wedge n))
    (hb : b ∈ Set.Icc (0:ℝ) (wedge n)) : |a-b| < π := by
  have hw : wedge n < π := sub_lt_self _ (by positivity)
  exact abs_lt.mpr ⟨by linarith [ha.1,hb.2],by linarith [ha.2,hb.1]⟩

lemma turn_unique (hn : 5 ≤ n) (i : Fin n) (h : turn a (side i) = turn b (side i))
    (ha : |a-c| < π) (hb : |b-c| < π) : a = b := by
  have he := turn_dot a b (side_unit (show 3 ≤ n by omega) i)
  rw [h,real_inner_self_eq_norm_sq,turn_norm,side_unit (by omega),one_pow] at he
  obtain ⟨h₁,h₂⟩ := abs_lt.mp ha
  obtain ⟨h₃,h₄⟩ := abs_lt.mp hb
  exact sub_eq_zero.mp ((cos_eq_one_iff_of_lt_of_lt (by linarith : -(2*π)<a-b)
    (by linarith)).mp he.symm)

end Polygon.Transfer.Shear.Axis.Strips.Sector

