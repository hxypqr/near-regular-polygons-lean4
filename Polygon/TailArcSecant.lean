import Polygon.Basic

/-! # Recovering derivative estimates on a closed interval

A forward or backward interval of prescribed length is always available,
including at both endpoints. A secant slope and the bound on the next
derivative control the value of the first derivative. -/
noncomputable section
namespace Polygon.Tail.Arc
open Filter Set Topology
open scoped ContDiff

abbrev segment := Icc (0:ℝ) 1

lemma subsegment {x r : ℝ} (hx : x ∈ segment) (hr : 0 < r) (hs : r ≤ 1/2) :
    ∃ a b : ℝ, 0 ≤ a ∧ b ≤ 1 ∧ x ∈ Icc a b ∧ b-a = r ∧ a < b := by
  rcases hx with ⟨hl,hu⟩
  by_cases h : x+r ≤ 1
  · exact ⟨x,x+r,hl,h,⟨le_rfl,by linarith⟩,by ring,by linarith⟩
  exact ⟨x-r,x,by linarith,hu,⟨by linarith,le_rfl⟩,by ring,by linarith⟩

lemma secant {f : ℝ → ℝ} (hf : DifferentiableOn ℝ f segment)
    (hd : DifferentiableOn ℝ (derivWithin f segment) segment)
    {A B : ℝ} (hb : 0 ≤ B) (h₀ : ∀ y ∈ segment, ‖f y‖ ≤ A)
    (h₂ : ∀ y ∈ segment, ‖derivWithin (derivWithin f segment) segment y‖ ≤ B)
    {x r : ℝ} (hx : x ∈ segment) (hr : 0 < r) (hs : r ≤ 1/2) :
    ‖derivWithin f segment x‖ ≤ B*r + (A+A)/r := by
  obtain ⟨a,b,ha,hb',hx',he,hab⟩ := subsegment hx hr hs
  have hsub := Icc_subset_Icc ha hb'
  obtain ⟨c,hc,hslope⟩ := exists_hasDerivAt_eq_slope f (derivWithin f segment)
    hab (hf.continuousOn.mono hsub) (by
      intro y hy
      have hy' := Ioo_subset_Ioo ha hb' hy
      exact (hf y (Ioo_subset_Icc_self hy')).hasDerivWithinAt.hasDerivAt
        (Icc_mem_nhds hy'.1 hy'.2))
  have hc' := hsub (Ioo_subset_Icc_self hc)
  have hl := Convex.norm_image_sub_le_of_norm_derivWithin_le hd h₂ (convex_Icc _ _) hc' hx
  have he' : ‖x-c‖ ≤ r := by
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hc.1,hc.2,hx'.1,hx'.2]
  refine (norm_le_norm_sub_add (derivWithin f segment x) (derivWithin f segment c)).trans
    (add_le_add (hl.trans (mul_le_mul_of_nonneg_left he' hb)) ?_)
  rw [hslope,he,norm_div,Real.norm_of_nonneg hr.le]
  exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
    (add_le_add (h₀ b (hsub (right_mem_Icc.mpr hab.le))) (h₀ a (hsub (left_mem_Icc.mpr hab.le))))) hr.le

end Polygon.Tail.Arc
