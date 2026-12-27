import Polygon.OrbitShearReadEntrance

/-! # Reducing an arbitrary development frame to a chord at the launch vertex -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Scan
open Real OrbitMark RegularTiles Billiard
variable {n : ℕ} [NeZero n] {K : Body} {L : Leg n} {x y : ℝ}

/-- The n possible unoriented vertical axes, including the tangent
axis j=0 at the extreme vertex of a tile. -/
def direction (n j : ℕ) := ((j:ℝ)-1)*(π/n)

omit [NeZero n] in
lemma reduce_index (hn : 5 ≤ n) (k : ℤ) :
    ∃ j : ℕ, j < n ∧ ∃ m : ℤ, k*(π/n) = direction n j + m*π := by
  have hn' : (0:ℤ) < n := by omega
  let a : ℤ := (k+1)%n
  let m : ℤ := (k+1)/n
  have ha : 0 ≤ a := Int.emod_nonneg _ hn'.ne'
  have hb : a < n := Int.emod_lt_of_pos _ hn'
  have h : k = (a.toNat:ℤ)-1+n*m := by
    rw [Int.toNat_of_nonneg ha]
    unfold a m
    linarith [Int.emod_add_mul_ediv (k+1) n]
  have he : (k:ℝ) = (a.toNat:ℝ)-1+n*m := by exact_mod_cast h
  refine ⟨a.toNat,by omega,m,?_⟩
  rw [he,direction,add_mul]
  field_simp

lemma framed_axes (hn : 5 ≤ n) (h : Framed L x y) :
    ∃ j : ℕ, j < n ∧
      x^2 = (L.length 0 * sin (bearing L-direction n j))^2 ∧
      y^2 = (L.length 0 * cos (bearing L-direction n j))^2 := by
  obtain ⟨k,t,ht,rfl,rfl⟩ := h
  obtain ⟨j,hj,m,he⟩ := reduce_index hn k
  have hm : cos (m*π)^2 = 1 := by rw [← sq_abs,abs_cos_int_mul_pi,one_pow]
  have h₁ : sin t ^ 2 = sin (bearing L-direction n j)^2 := by
    rcases ht with rfl|rfl <;>
      rw [he,← sub_sub] <;> simp only [sin_neg,neg_sq,sin_sub (bearing L-direction n j),
        sin_int_mul_pi,mul_zero,sub_zero,mul_pow,hm,mul_one]
  have h₂ : cos t ^ 2 = cos (bearing L-direction n j)^2 := by
    rcases ht with rfl|rfl <;>
      rw [he,← sub_sub] <;> simp only [cos_neg,cos_sub (bearing L-direction n j),
        sin_int_mul_pi,mul_zero,add_zero,mul_pow,hm,mul_one]
  exact ⟨j,hj,by rw [dx,mul_pow,neg_sq,h₁,mul_pow],by rw [dy,mul_pow,h₂,mul_pow]⟩

lemma launch_split (hn : 5 ≤ n) (hK : Regular n K) (ht : Trajectory K L 0) (j : ℕ) :
    outgoing L = (L.length 0 * sin (bearing L-direction n j)) • J (up L.start j) +
      (L.length 0 * cos (bearing L-direction n j)) • up L.start j := by
  have he : turn (bearing L-direction n j) (up L.start j) = turn (bearing L) (side L.start) := by
    change turn _ (turn (direction n j) _) = _
    rw [turn_comp,sub_add_cancel]
  rw [launch_vector hn hK ht,← he,turn,rot_apply,smul_add,smul_smul,smul_smul,add_comm]

end Polygon.Transfer.Shear.Axis.Strips.Scan

