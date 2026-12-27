import Polygon.BridgeRegion
import Polygon.BridgeExits

/-! Euclidean coordinates along the first edge and the two adjacent walls. -/
noncomputable section
namespace Polygon.Chord
open Set Real Contact Tangential
open scoped RealInnerProductSpace

def slope (n : ℕ) := cot (2*(π/n))

variable {n : ℕ}

lemma sin_pos (hn : 3 ≤ n) : 0 < sin (2*(π/n)) := by
  obtain ⟨hd,he,_⟩ := geom hn
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  exact sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)

theorem slope_bound (hn : 3 ≤ n) : (Hinge.Tent.negpart (slope n))^2 ≤ 1/3 := by
  rw [Hinge.Tent.negpart,slope,cot_eq_cos_div_sin]
  by_cases h : n = 3
  · subst n
    rw [Nat.cast_ofNat,show 2*(π/3) = π - π/3 by ring,cos_pi_sub,sin_pi_sub,
      cos_pi_div_three,sin_pi_div_three,neg_div,neg_neg,max_eq_right (by positivity)]
    have hp : 0 < √(3:ℝ) := by positivity
    field_simp
    nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  · obtain ⟨hd,he,_⟩ := geom hn
    have h4 : (4:ℝ) ≤ n := by exact_mod_cast (show 4 ≤ n by omega)
    have hc : 0 ≤ cos (2*(π/n)) :=
      cos_nonneg_of_mem_Icc ⟨by nlinarith [pi_pos], by nlinarith⟩
    rw [max_eq_left (neg_nonpos.mpr (div_nonneg hc (sin_pos hn).le))]
    norm_num

variable [NeZero n]

def forward (n : ℕ) := ray 1 (π/n+π/2)
def point (n : ℕ) [NeZero n] (x y : ℝ) :=
  vertex n 0 + x • forward n - y • normal n 0

lemma normal0 : normal n 0 = ray 1 (π/n) := by simp [normal]

lemma forward_eq (hn : 3 ≤ n) :
    forward n = vertex n 1 - vertex n 0 := by
  have hr : 0 < 2 * sin (π/n) := inv_pos.mp (geom hn).2.2.1
  have hp : sin (π/n) ≠ 0 := by linarith
  rw [vertex_expr,vertex_expr,Fin.val_zero,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),
    Nat.cast_one,one_mul,Nat.cast_zero,zero_mul,show 2*π/n = 2*(π/n) by ring]
  ext i
  fin_cases i <;> simp [forward,ray,cos_two_mul',sin_two_mul,cos_add_pi_div_two,sin_add_pi_div_two] <;> field_simp
  all_goals nlinarith [sin_sq_add_cos_sq (π/n)]

lemma foot (hn : 3 ≤ n) (s : ℝ) :
    onEdge (0:Fin n) s = vertex n 0 + s • forward n := by
  rw [onEdge,along,zero_add,forward_eq hn]
  module

lemma point_dist (hn : 3 ≤ n) (s x y : ℝ) :
    dist (onEdge (0:Fin n) s) (point n (s+x) y)^2 = x^2+y^2 := by
  rw [dist_comm,foot hn,point,dist_eq_norm,show vertex n 0 + (s+x) • forward n -
      y • normal n 0 - (vertex n 0 + s • forward n) = x • forward n - y • normal n 0 by module,
    norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    forward,normal0,ray_norm zero_le_one,ray_norm zero_le_one,ray_inner,eval,
    add_sub_cancel_left,cos_pi_div_two]
  simp [sq_abs]

lemma prev_normal (hn : 3 ≤ n) : normal n (0-1) = ray 1 (-(π/n)) := by
  have h := Contact.turn hn ((0:Fin n)-1)
  rw [sub_add_cancel,Fin.val_zero,Nat.cast_zero,zero_mul] at h
  rw [normal]
  rcases h with h|h
  · rw [show (↑((0:Fin n)-1).val:ℝ)*(2*π/n)+π/n = -(π/n) by linarith]
  · rw [show (↑((0:Fin n)-1).val:ℝ)*(2*π/n)+π/n = -(π/n)+2*π by linarith]
    simp [ray]

lemma next_normal (hn : 3 ≤ n) : normal n 1 = ray 1 (3*(π/n)) := by
  rw [normal,Fin.val_one',Nat.mod_eq_of_lt (by omega : 1 < n),Nat.cast_one,
    show 1*(2*π/n)+π/n = 3*(π/n) by ring]

lemma base_iff (hn : 3 ≤ n) (x y : ℝ) :
    point n x y ∈ below (0:Fin n) ↔ 0 < y := by
  change dot _ _ < _ ↔ _
  rw [point,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    (reference_frame hn).start,dot_eval,dot_eval,normal0,forward,ray_inner,ray_inner,
    eval,eval,sub_self,cos_zero,show π/n-(π/n+π/2) = -(π/2) by ring,cos_neg,cos_pi_div_two]
  simp

lemma prev_iff (hn : 3 ≤ n) (x y : ℝ) :
    point n x y ∈ below ((0:Fin n)-1) ↔ -slope n*y < x := by
  change dot _ _ < _ ↔ _
  rw [point,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    (reference_frame hn).prev,dot_eval,dot_eval,prev_normal hn,forward,normal0,
    ray_inner,ray_inner,eval,eval,show -(π/n)-(π/n+π/2) = -(2*(π/n)+π/2) by ring,
    show -(π/n)-π/n = -(2*(π/n)) by ring,cos_neg,cos_add_pi_div_two,cos_neg,
    slope,cot_eq_cos_div_sin,← neg_div,div_mul_eq_mul_div,div_lt_iff₀ (sin_pos hn)]
  constructor <;> intro h <;> linarith

lemma next_iff (hn : 3 ≤ n) (x y : ℝ) :
    point n x y ∈ below (1:Fin n) ↔ x < 1+slope n*y := by
  have hpt : point n x y = vertex n 1 + (x-1) • forward n - y • normal n 0 := by
    rw [point,forward_eq hn]
    module
  change dot _ _ < _ ↔ _
  rw [hpt,map_sub,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    (reference_frame hn).start,dot_eval,dot_eval,next_normal hn,forward,normal0,
    ray_inner,ray_inner,eval,eval,show 3*(π/n)-(π/n+π/2) = 2*(π/n)-π/2 by ring,
    show 3*(π/n)-π/n = 2*(π/n) by ring,cos_sub_pi_div_two,
    slope,cot_eq_cos_div_sin,← sub_lt_iff_lt_add',div_mul_eq_mul_div,lt_div_iff₀ (sin_pos hn)]
  constructor <;> intro h <;> linarith

end Polygon.Chord
