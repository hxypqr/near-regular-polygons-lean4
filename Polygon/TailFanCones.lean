import Polygon.TailFanSupport
import Polygon.TailFanCrossing
import Polygon.TailCell

/-! # The closed radial sectors and their common faces

An edge functional is normalized to take the value one at the two
generating rays. It is strictly smaller at all other vertices. Thus
on the intersection of two sectors, a generator with nonzero weight
must belong to both edges. This also covers the common origin.
-/
noncomputable section
namespace Polygon
namespace Tail.Fan
open OrbitMark Selection Set

variable {n : ℕ} [NeZero n]

def sector (i : Fin n) : Set Plane :=
  {x | 0 ≤ wedge (vertex n i) x ∧ 0 ≤ wedge x (vertex n (i+1))}

theorem sector_closed (i : Fin n) : IsClosed (sector i) := by
  have h₁ : Continuous (fun x : Plane => wedge (vertex n i) x) := by
    unfold wedge
    fun_prop
  have h₂ : Continuous (fun x : Plane => wedge x (vertex n (i+1))) := by
    unfold wedge
    fun_prop
  exact (isClosed_le continuous_const h₁).inter (isClosed_le continuous_const h₂)

theorem sector_cover (hn : 3 ≤ n) : (⋃ i : Fin n, sector i) = univ := by
  apply eq_univ_of_forall
  intro x
  exact mem_iUnion.mpr (crossing _ (vertex_sum hn) x)

theorem sector_convex (i : Fin n) : Convex ℝ (sector i) := by
  intro x hx y hy a b ha hb _
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  constructor
  · simp only [wedge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at *
    linear_combination a * hx₁ + b * hy₁
  · simp only [wedge,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at *
    linear_combination a * hx₂ + b * hy₂

lemma sector_oriented (hn : 3 ≤ n) (i : Fin n) :
    0 < wedge (vertex n i) (vertex n (i+1)) := radial_pos hn i

private lemma wedge_self (x : Plane) : wedge x x = 0 := by unfold wedge; ring

theorem cell_sector (hn : 3 ≤ n) (i : Fin n) : Physical.cell i ⊆ sector i := by
  refine convexHull_min ?_ (sector_convex i)
  intro x hx
  simp only [mem_insert_iff,mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · simp [sector,wedge]
  · exact ⟨(wedge_self _).ge,(sector_oriented hn i).le⟩
  · exact ⟨(sector_oriented hn i).le,(wedge_self _).ge⟩

theorem sector_decompose (hn : 3 ≤ n) (i : Fin n) {x : Plane} (h : x ∈ sector i) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ x = a • vertex n i + b • vertex n (i+1) := by
  have hp := sector_oriented hn i
  exact ⟨_,_,div_nonneg h.2 hp.le,div_nonneg h.1 hp.le,(cramer hp.ne' x).symm⟩

def supportForm (i : Fin n) : Plane →ₗ[ℝ] ℝ where
  toFun x := (wedge (vertex n i) x + wedge x (vertex n (i+1))) /
    wedge (vertex n i) (vertex n (i+1))
  map_add' := by intro x y; simp [wedge]; ring
  map_smul' := by intro a x; simp [wedge]; ring

theorem supportForm_ends (hn : 3 ≤ n) (i : Fin n) :
    supportForm i (vertex n i) = 1 ∧ supportForm i (vertex n (i+1)) = 1 := by
  simp [supportForm,wedge_self,(sector_oriented hn i).ne']

theorem supportForm_le (hn : 3 ≤ n) (i j : Fin n) :
    supportForm i (vertex n j) ≤ 1 := by
  by_cases h₀ : j = i
  · rw [h₀,(supportForm_ends hn i).1]
  by_cases h₁ : j = i+1
  · rw [h₁,(supportForm_ends hn i).2]
  exact ((div_lt_one (sector_oriented hn i)).mpr (vertex_support hn i j h₀ h₁)).le

theorem supportForm_max (hn : 3 ≤ n) {x : Plane} {i : Fin n} (h : x ∈ sector i)
    (j : Fin n) : supportForm j x ≤ supportForm i x := by
  obtain ⟨a,b,ha,hb,rfl⟩ := sector_decompose hn i h
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,(supportForm_ends hn i).1,
    (supportForm_ends hn i).2]
  exact add_le_add (smul_le_smul_of_nonneg_left (supportForm_le hn j i) ha)
    (smul_le_smul_of_nonneg_left (supportForm_le hn j (i+1)) hb)

lemma common_ray (hn : 3 ≤ n) (p : space n) (i j : Fin n) (a : ℝ)
    (h : a * supportForm j (vertex n i) = a) :
    a • forward p j (vertex n i) = a • (vertex n i + read i p) := by
  by_cases h₀ : i = j
  · rw [h₀,left_ray hn]
  by_cases h₁ : i = j+1
  · rw [h₁,right_ray hn]
  have hs : supportForm j (vertex n i) < 1 :=
    (div_lt_one (sector_oriented hn j)).mpr (vertex_support hn j i h₀ h₁)
  have ha : a = 0 := by
    by_contra ha
    exact hs.ne (mul_left_cancel₀ ha (h.trans (mul_one a).symm))
  rw [ha,zero_smul,zero_smul]

theorem forward_agree (hn : 3 ≤ n) (p : space n) {i j : Fin n} {x : Plane}
    (hi : x ∈ sector i) (hj : x ∈ sector j) : forward p i x = forward p j x := by
  have he := le_antisymm (supportForm_max hn hi j) (supportForm_max hn hj i)
  obtain ⟨a,b,ha,hb,rfl⟩ := sector_decompose hn i hi
  simp only [map_add,map_smul,smul_eq_mul,(supportForm_ends hn i).1,
    (supportForm_ends hn i).2,mul_one] at he
  have h₁ := mul_le_of_le_one_right ha (supportForm_le hn j i)
  have h₂ := mul_le_of_le_one_right hb (supportForm_le hn j (i+1))
  have ha' : a * supportForm j (vertex n i) = a := by linarith
  have hb' : b * supportForm j (vertex n (i+1)) = b := by linarith
  rw [map_add,map_add,map_smul,map_smul,map_smul,map_smul,left_ray hn,right_ray hn,
    common_ray hn p i j a ha',common_ray hn p (i+1) j b hb']

end Tail.Fan
end Polygon
