import Polygon.OrbitRouteContactArc

/-! # Crossing a half-line in a development by less than a half turn -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set

lemma ray_cross (F D : Plane →ₗ[ℝ] ℝ) (o x y : Plane) {α β r s : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ha : 0 ≤ α) (hb : 0 ≤ β) (hh : α+β < π)
    (hx : F (x-o) = -(r*sin α)) (hx' : D (x-o) = -(r*cos α))
    (hy : F (y-o) = s*sin β) (hy' : D (y-o) = -(s*cos β)) :
    ∃ p ∈ segment ℝ x y, F (p-o) = 0 ∧ D (p-o) < 0 := by
  rcases ha.eq_or_lt with ha|ha
  · refine ⟨x,left_mem_segment ..,?_,?_⟩
    · rw [hx,←ha,sin_zero,mul_zero,neg_zero]
    rw [hx',←ha,cos_zero,mul_one]
    exact neg_neg_of_pos hr
  rcases hb.eq_or_lt with hb|hb
  · refine ⟨y,right_mem_segment ..,?_,?_⟩
    · rw [hy,←hb,sin_zero,mul_zero]
    rw [hy',←hb,cos_zero,mul_one]
    exact neg_neg_of_pos hs
  have hx₀ := mul_pos hr (sin_pos_of_pos_of_lt_pi ha (by linarith : α < π))
  have hy₀ := mul_pos hs (sin_pos_of_pos_of_lt_pi hb (by linarith : β < π))
  let d := r*sin α + s*sin β
  have hd : 0 < d := add_pos hx₀ hy₀
  let a := s*sin β / d
  let b := r*sin α / d
  have he : a+b = 1 := by
    rw [show a+b=(s*sin β+r*sin α)/d by unfold a b;rw [add_div],add_comm]
    exact div_self hd.ne'
  refine ⟨a • x+b • y,⟨a,b,(div_pos hy₀ hd).le,(div_pos hx₀ hd).le,he,rfl⟩,?_⟩
  have ht : a • x + b • y - o = a • (x-o)+b • (y-o) := by
    rw [show a=1-b by linarith];module
  rw [ht,map_add,map_add,map_smul,map_smul,map_smul,map_smul,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,hx,hx',hy,hy']
  constructor
  · unfold a b
    ring
  · have hi : 0 < r*s*sin (α+β)/d := div_pos
      (mul_pos (mul_pos hr hs) (sin_pos_of_pos_of_lt_pi (add_pos ha hb) hh)) hd
    rw [sin_add] at hi
    unfold a b
    field_simp at hi ⊢
    linarith

end Polygon.Transfer.NormalForm.Sectors
