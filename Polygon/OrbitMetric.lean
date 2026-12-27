import Mathlib

/-! # Orbit distances on the complement of the fixed subspace

A direct argument gives the uniform separation threshold 1/4. If more
than half the group sends y into that ball about x, all translates of
this set intersect it, forcing every group element to move x by at most
1/2. The group average vanishes, which contradicts normalization.
-/

noncomputable section
namespace Polygon
namespace OrbitMetric
open Finset

variable {G V : Type} [Group G] [Fintype G] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable (ρ : G →* (V →ₗ[ℝ] V)) {n : ℕ}

def Orthogonal := ∀ g x, ‖ρ g x‖ = ‖x‖
def Moving := ∀ x, (∀ g, ρ g x = x) → x = 0

theorem average_zero (hm : Moving ρ) (x : V) : ∑ g : G, ρ g x = 0 := by
  apply hm
  intro h
  rw [map_sum]
  have he : ∑ i : G, ρ (h*i) x = ∑ i : G, ρ i x :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun g => ρ g x)
  simpa only [map_mul,Module.End.mul_apply] using he

private theorem overlap (s : Finset G) (hs : Fintype.card G < 2*s.card) (h : G) :
    ∃ g ∈ s, h*g ∈ s := by
  classical
  let t := s.image (h * ·)
  have ht : t.card = s.card := card_image_of_injective _ (mul_right_injective h)
  have hne : 0 < (s ∩ t).card := by
    have := card_union_add_card_inter s t
    have := card_le_univ (s ∪ t)
    omega
  obtain ⟨a,ha⟩ := card_pos.mp hne
  obtain ⟨ha,ht⟩ := mem_inter.mp ha
  obtain ⟨g,hg,rfl⟩ := mem_image.mp ht
  exact ⟨g,hg,ha⟩

open scoped Classical in
def short (x y : V) := univ.filter (fun g : G => ‖x-ρ g y‖ < 1/4)

theorem short_card_of_zero (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ)
    (x y : V) (hz : ∑ g : G, ρ g x = 0) (hxy : max ‖x‖ ‖y‖ = 1) : (short ρ x y).card ≤ n := by
  classical
  by_contra! h
  have hmoved (a : G) : ‖x - ρ a x‖ ≤ 1/2 := by
    obtain ⟨g,hg,hag⟩ := overlap (short ρ x y) (by omega) a
    have h₁ := (mem_filter.mp hg).2
    have h₂ := (mem_filter.mp hag).2
    rw [map_mul,Module.End.mul_apply] at h₂
    have he : x - ρ a x = x - ρ a (ρ g y) + -(ρ a (x - ρ g y)) := by
      rw [map_sub];abel
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_neg,ho]
    linarith
  have hx : ‖x‖ ≤ 1/2 := by
    have he : ∑ g : G, (x - ρ g x) = (Fintype.card G : ℝ) • x := by
      rw [sum_sub_distrib,hz,sub_zero,sum_const,card_univ,Nat.cast_smul_eq_nsmul]
    have hu := (norm_sum_le _ (fun g : G => x - ρ g x)).trans
      (sum_le_sum (s := univ) (fun g _ => hmoved g))
    rw [he,norm_smul,Real.norm_natCast,sum_const,card_univ,nsmul_eq_mul] at hu
    exact le_of_mul_le_mul_left hu (by positivity)
  obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (short ρ x y).card by omega)
  have hy := norm_le_norm_sub_add (ρ g y) x
  rw [ho,norm_sub_rev] at hy
  have := (mem_filter.mp hg).2
  exact (max_lt_iff.mpr ⟨by linarith,by linarith⟩).ne hxy

/-- At least n long distances pay for n powers of the smallest distance. -/
theorem power_le_product_of_zero (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ)
    (x y : V) (hz : ∑ g : G, ρ g x = 0) (hxy : max ‖x‖ ‖y‖ = 1) :
    ∃ a : G, ‖x-ρ a y‖^n * (1/4:ℝ)^n ≤ ∏ g : G, ‖x-ρ g y‖ := by
  classical
  have h := short_card_of_zero ρ hc ho x y hz hxy
  obtain ⟨t,ht,hc'⟩ := exists_subset_card_eq
    (show n ≤ (short ρ x y)ᶜ.card by rw [card_compl,hc];omega)
  have ht' : tᶜ.card = n := by rw [card_compl,hc,hc'];omega
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun g : G => ‖x-ρ g y‖) univ_nonempty
  refine ⟨a,?_⟩
  rw [← prod_mul_prod_compl t,mul_comm]
  apply mul_le_mul _ _ (by positivity) (prod_nonneg fun _ _ => norm_nonneg _)
  · rw [← hc',← prod_const]
    refine prod_le_prod (fun _ _ => by norm_num) (fun g hg => le_of_not_gt fun hg' => ?_)
    exact (mem_compl.mp (ht hg)) (mem_filter.mpr ⟨mem_univ _,hg'⟩)
  · rw [← ht',← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun g _ => ha g (mem_univ _))

theorem short_card (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ) (hm : Moving ρ)
    (x y : V) (hxy : max ‖x‖ ‖y‖ = 1) : (short ρ x y).card ≤ n :=
  short_card_of_zero ρ hc ho x y (average_zero ρ hm x) hxy

theorem power_le_product (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ) (hm : Moving ρ)
    (x y : V) (hxy : max ‖x‖ ‖y‖ = 1) :
    ∃ a : G, ‖x-ρ a y‖^n * (1/4:ℝ)^n ≤ ∏ g : G, ‖x-ρ g y‖ :=
  power_le_product_of_zero ρ hc ho x y (average_zero ρ hm x) hxy

end OrbitMetric
end Polygon
