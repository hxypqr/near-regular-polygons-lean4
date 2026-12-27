import Polygon.OrbitMetric
import Polygon.OrbitMetricDirection
import Polygon.OrbitMetricProduct

/-! # Generator stability with the half-order exponent

For an orthogonal action of order 2n without fixed vectors, polynomial
generation and homogeneity in degrees at most n imply the desired power
bound on the closed unit ball. A linear fixed coordinate can then be
adjoined at no cost to the exponent.
-/

noncomputable section
namespace Polygon
namespace OrbitMetric
open Finset

variable {G V ι : Type} [Group G] [Fintype G] [Fintype ι]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
variable (ρ : G →* (V →ₗ[ℝ] V)) (p : ι → V → ℝ) {n : ℕ}

theorem normalized_of_zero (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ)
    (hp : Generates ρ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, (∑ g : G, ρ g x) = 0 → max ‖x‖ ‖y‖ = 1 →
      ∃ g : G, ‖x - ρ g y‖^n ≤ C * gap p x y := by
  classical
  have hn : n ≠ 0 := by have := Fintype.card_pos (α := G); omega
  obtain ⟨S,c,hc',hs⟩ := directions G V
  obtain ⟨M,hM,hm'⟩ := product_bound_finite ρ p hp S
  let b := (1/4:ℝ)^n * c^(Fintype.card G)
  have hb : 0 < b := by unfold b; positivity
  refine ⟨M/b,by positivity,fun x y hz hxy => ?_⟩
  by_cases he : ∃ g, x - ρ g y = 0
  · obtain ⟨g,hg⟩ := he
    refine ⟨g,?_⟩
    rw [hg,norm_zero,zero_pow hn]
    exact mul_nonneg (by positivity) (gap_nonneg p x y)
  push Not at he
  obtain ⟨a,ha⟩ := power_le_product_of_zero ρ hc ho x y hz hxy
  obtain ⟨v,hv,h⟩ := hs (fun g => x - ρ g y) he
  have ht : c^(Fintype.card G) * (∏ g : G, ‖x - ρ g y‖) ≤ |product ρ v x y| := by
    rw [product,abs_prod,← card_univ,← prod_const,← prod_mul_distrib]
    exact prod_le_prod (fun g _ => mul_nonneg hc'.le (norm_nonneg _)) (fun g _ => h g)
  obtain ⟨hx,hy⟩ := max_le_iff.mp hxy.le
  refine ⟨a,?_⟩
  rw [div_mul_eq_mul_div,le_div_iff₀ hb]
  unfold b
  rw [← mul_assoc,mul_comm _ (c^_)]
  exact (mul_le_mul_of_nonneg_left ha (by positivity)).trans (ht.trans (hm' v hv _ _ hx hy))

theorem normalized (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ) (hm : Moving ρ)
    (hp : Generates ρ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, max ‖x‖ ‖y‖ = 1 →
      ∃ g : G, ‖x - ρ g y‖^n ≤ C * gap p x y := by
  obtain ⟨C,hC,h⟩ := normalized_of_zero ρ p hc ho hp
  exact ⟨C,hC,fun x y => h x y (average_zero ρ hm x)⟩

def Degrees (p : ι → V → ℝ) (n : ℕ) :=
  ∀ i, ∃ d : ℕ, d ≤ n ∧ ∀ (r : ℝ) (x : V), p i (r • x) = r^d * p i x

omit [Group G] [Fintype G] [FiniteDimensional ℝ V] in
theorem gap_scale (hd : Degrees p n) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (x y : V) :
    r^n * gap p x y ≤ gap p (r • x) (r • y) := by
  rw [gap,← Real.norm_of_nonneg (pow_nonneg hr n),← norm_smul]
  apply (pi_norm_le_iff_of_nonneg (gap_nonneg _ _ _)).mpr
  intro i
  obtain ⟨d,h,h'⟩ := hd i
  refine le_trans ?_ (norm_le_pi_norm (fun j => p j (r • x) - p j (r • y)) i)
  simp only [Pi.smul_apply,smul_eq_mul,h',← mul_sub,Real.norm_eq_abs,abs_mul,abs_pow,
    abs_of_nonneg hr]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hr hr' h) (abs_nonneg _)

theorem stability_of_zero (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ)
    (hp : Generates ρ p) (hd : Degrees p n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, (∑ g : G, ρ g x) = 0 → ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∃ g : G, ‖x - ρ g y‖^n ≤ C * gap p x y := by
  obtain ⟨C,hC,h⟩ := normalized_of_zero ρ p hc ho hp
  have hn : n ≠ 0 := by have := Fintype.card_pos (α := G); omega
  refine ⟨C,hC,fun x y hz hx hy => ?_⟩
  let r := max ‖x‖ ‖y‖
  have hr : 0 ≤ r := (norm_nonneg _).trans (le_max_left _ _)
  rcases hr.eq_or_lt with he|hr
  · have hx' := norm_eq_zero.mp (le_antisymm
      ((le_max_left ‖x‖ ‖y‖).trans_eq he.symm) (norm_nonneg x))
    have hy' := norm_eq_zero.mp (le_antisymm
      ((le_max_right ‖x‖ ‖y‖).trans_eq he.symm) (norm_nonneg y))
    refine ⟨1,?_⟩
    rw [hx',hy',map_zero,sub_zero,norm_zero,zero_pow hn]
    exact mul_nonneg hC.le (gap_nonneg _ _ _)
  let a := r⁻¹ • x
  let b := r⁻¹ • y
  have h₁ : r • a = x := smul_inv_smul₀ hr.ne' _
  have h₂ : r • b = y := smul_inv_smul₀ hr.ne' _
  have hh : max ‖a‖ ‖b‖ = 1 := by
    unfold a b
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      ← mul_max_of_nonneg _ _ (by positivity : 0 ≤ r⁻¹)]
    exact inv_mul_cancel₀ hr.ne'
  have ha : ∑ g : G, ρ g a = 0 := by simp only [a,map_smul,← Finset.smul_sum,hz,smul_zero]
  obtain ⟨g,hg⟩ := h a b ha hh
  refine ⟨g,?_⟩
  rw [← h₁,← h₂,map_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hr.le,mul_pow]
  apply (mul_le_mul_of_nonneg_left hg (pow_nonneg hr.le n)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (gap_scale p hd hr.le (max_le hx hy) a b) hC.le

theorem stability (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ) (hm : Moving ρ)
    (hp : Generates ρ p) (hd : Degrees p n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ∃ g : G, ‖x - ρ g y‖^n ≤ C * gap p x y := by
  obtain ⟨C,hC,h⟩ := stability_of_zero ρ p hc ho hp hd
  exact ⟨C,hC,fun x y => h x y (average_zero ρ hm x)⟩

/-- Restore the fixed line. The left side dominates the distance in the
orthogonal direct sum. The right side uses the sup norm on the generators
together with the linear coordinate on that line. -/
theorem with_fixed_line (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ) (hm : Moving ρ)
    (hp : Generates ρ p) (hd : Degrees p n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ∀ s t : ℝ, |s-t| ≤ 1 →
      ∃ g : G, (|s-t| + ‖x - ρ g y‖)^n ≤ C * max |s-t| (gap p x y) := by
  obtain ⟨C,hC,h⟩ := stability ρ p hc ho hm hp hd
  have hn : 1 ≤ n := by have := Fintype.card_pos (α := G); omega
  refine ⟨2^n * max 1 C,by positivity,fun x y hx hy s t hst => ?_⟩
  obtain ⟨g,hg⟩ := h _ _ hx hy
  refine ⟨g,?_⟩
  have hs : |s-t|^n ≤ |s-t| := by
    simpa using pow_le_pow_of_le_one (abs_nonneg _) hst hn
  have h₁ : |s-t| + ‖x - ρ g y‖ ≤ 2 * max |s-t| ‖x - ρ g y‖ := by
    rw [two_mul]
    exact add_le_add (le_max_left _ _) (le_max_right _ _)
  apply (pow_le_pow_left₀ (by positivity) h₁ n).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total |s-t| ‖x - ρ g y‖ with h'|h'
  · rw [max_eq_right h']
    exact hg.trans (mul_le_mul (le_max_right _ _) (le_max_right _ _)
      (gap_nonneg _ _ _) (by positivity))
  · rw [max_eq_left h']
    apply hs.trans
    exact (le_max_left _ _).trans (le_mul_of_one_le_left
      ((abs_nonneg _).trans (le_max_left _ _)) (le_max_left _ _))

end OrbitMetric
end Polygon
