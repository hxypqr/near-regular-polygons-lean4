import Polygon.TailArcHeat
import Polygon.CornerRateClassical

/-! # Short-time estimates after subtracting the two leading heat terms

Polynomial bounds of degree two in inverse time are preserved on removing
the area term, the perimeter term and any smooth fixed function of the arc. -/

noncomputable section
namespace Polygon
namespace Tail
open Real Filter Topology Set OrbitMark OrbitFactor Erosion
open scoped ContDiff

def Quadratic (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ContDiffOn ℝ j (F t) (Icc 0 1) ∧
    ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin j (F t) (Icc 0 1) s‖ ≤ B*(t⁻¹)^2

namespace Quadratic
variable {F G : ℝ → ℝ → ℝ} {g : ℝ → ℝ}

lemma add (h : Quadratic F) (k : Quadratic G) : Quadratic (fun t => F t + G t) := by
  intro j
  obtain ⟨A,hA,ha⟩ := h j
  obtain ⟨B,hB,hb⟩ := k j
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := ha t ht
  obtain ⟨h₃,h₄⟩ := hb t ht
  refine ⟨h₁.add h₃,fun s hs => ?_⟩
  rw [iteratedDerivWithin_add hs (uniqueDiffOn_Icc zero_lt_one) (h₁ s hs) (h₃ s hs),add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₂ s hs) (h₄ s hs))

lemma sub (h : Quadratic F) (k : Quadratic G) : Quadratic (fun t => F t - G t) := by
  intro j
  obtain ⟨A,hA,ha⟩ := h j
  obtain ⟨B,hB,hb⟩ := k j
  refine ⟨A+B,add_nonneg hA hB,?_⟩
  intro t ht
  obtain ⟨h₁,h₂⟩ := ha t ht
  obtain ⟨h₃,h₄⟩ := hb t ht
  refine ⟨h₁.sub h₃,fun s hs => ?_⟩
  rw [iteratedDerivWithin_sub hs (uniqueDiffOn_Icc zero_lt_one) (h₁ s hs) (h₃ s hs),add_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h₂ s hs) (h₄ s hs))

lemma divide (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) (d : ℝ → ℝ)
    (hd : ∀ t ∈ Ioc (0:ℝ) 1, t^2 ≤ d t) :
    Quadratic (fun t s => g s / d t) := by
  intro j
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)
  have hj : ContDiffOn ℝ j g (Icc 0 1) := hg.of_le (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hj.continuousOn_iteratedDerivWithin (m:=j) le_rfl hu)
  refine ⟨A,(norm_nonneg _).trans (hA 0 (left_mem_Icc.mpr zero_le_one)),?_⟩
  intro t ht
  have ht' := ht.1
  have hp : 0 < d t := lt_of_lt_of_le (by positivity) (hd t ht)
  dsimp only
  rw [show (fun s => g s / d t) = (fun s => (d t)⁻¹ * g s) from
    funext fun s => by rw [div_eq_mul_inv,mul_comm]]
  refine ⟨hj.const_smul (d t)⁻¹,fun s hs => ?_⟩
  rw [iteratedDerivWithin_const_mul hs hu _ (hj s hs),norm_mul,
    Real.norm_of_nonneg (inv_nonneg.mpr hp.le),inv_pow,mul_comm A]
  exact mul_le_mul (inv_anti₀ (by positivity) (hd t ht)) (hA s hs)
    (norm_nonneg _) (by positivity)

lemma sub_fixed (h : Quadratic F) (hg : ContDiffOn ℝ ∞ g (Icc 0 1)) :
    Quadratic (fun t => F t - g) := by
  apply h.sub
  simpa only [div_one] using divide hg (fun _ => 1)
    (fun t ht => pow_le_one₀ ht.1.le ht.2)

end Quadratic

variable {n : ℕ} [NeZero n] {R : Body}

theorem arc_terms (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0 : space n), ContDiffOn ℝ ∞ (area ∘ path hn hR x) (Icc 0 1) →
      ContDiffOn ℝ ∞ (perimeter ∘ path hn hR x) (Icc 0 1) →
      Quadratic (fun t s => CornerRate.twoTerms (path hn hR x s) t) := by
  filter_upwards [arc_heat hn hR] with x hx ha hp
  have heatQ : Quadratic (fun t s => heat (path hn hR x s) t) := by
    intro j
    obtain ⟨B,hB,h⟩ := hx j
    exact ⟨B,hB,fun t ht => h t ht.1⟩
  have areaQ := Quadratic.divide ha (fun t => 4*π*t) (by
    intro t ht
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by linarith [pi_gt_three,ht.2]) ht.1.le)
  have perimeterQ := Quadratic.divide hp (fun t => 8*√(π*t)) (by
    intro t ht
    have ht' := ht.1
    have hl : t ≤ √(π*t) := by
      rw [Real.le_sqrt ht'.le (by positivity),sq]
      exact mul_le_mul_of_nonneg_right (by linarith [pi_gt_three,ht.2]) ht'.le
    exact (pow_le_of_le_one ht'.le ht.2 (by decide : 2 ≠ 0)).trans
      (hl.trans (le_mul_of_one_le_left (by positivity) (by norm_num))))
  exact (heatQ.sub areaQ).add perimeterQ

end Tail
end Polygon
