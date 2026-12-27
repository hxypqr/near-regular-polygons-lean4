import Polygon.CapacityConvex

/-! Folding the two halves of every open side about the contact
midpoint. Convexity is retained and all vertex singularities move to
the left endpoint. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set MeasureTheory

structure Full (h : ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ (Ioo 0 1) h
  nonneg : ∀ x ∈ Ioo 0 1, 0 ≤ h x
  zero : h edge = 0

def both (h : ℝ → ℝ) (x : ℝ) := h x + h (1-x)

lemma left_mem : Ioc 0 edge ⊆ Ioo 0 1 :=
  fun _ hx => ⟨hx.1,hx.2.trans_lt (by norm_num [edge])⟩

lemma right_mem : MapsTo (fun x => 1-x) (Ioc 0 edge) (Ioo (0:ℝ) 1) := by
  intro x hx
  exact ⟨sub_pos.mpr (left_mem hx).2,sub_lt_self _ hx.1⟩

theorem Full.profile {h : ℝ → ℝ} (H : Full h) : Profile (both h) where
  convex := by
    refine ⟨convex_Ioc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    have h₁ := H.convex.2 (left_mem hx) (left_mem hy) ha hb hab
    have h₂ := H.convex.2 (right_mem hx) (right_mem hy) ha hb hab
    have he : 1-(a • x+b • y) = a • (1-x)+b • (1-y) := by
      simp only [smul_eq_mul]
      linarith
    unfold both
    rw [he,smul_add,smul_add,add_add_add_comm (a • h x)]
    exact add_le_add h₁ h₂
  cont := by
    have hc := H.convex.continuousOn isOpen_Ioo
    exact (hc.mono left_mem).add (hc.comp (continuousOn_const.sub continuousOn_id) right_mem)
  nonneg := fun x hx => add_nonneg (H.nonneg _ (left_mem hx)) (H.nonneg _ (right_mem hx))
  zero := by rw [both,show 1-edge = edge by norm_num [edge],H.zero,add_zero]

theorem sum_profiles {ι : Type*} [Fintype ι] (h : ι → ℝ → ℝ)
    (hh : ∀ i, Profile (h i)) : Profile (fun x => ∑ i, h i x) where
  convex := by
    refine ⟨convex_Ioc _ _,?_⟩
    intro x hx y hy a b ha hb hab
    rw [Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun i _ => (hh i).convex.2 hx hy ha hb hab)
  cont := continuousOn_finsetSum _ (fun i _ => (hh i).cont)
  nonneg := fun _ hx => Finset.sum_nonneg fun i _ => (hh i).nonneg _ hx
  zero := Finset.sum_eq_zero fun i _ => (hh i).zero

def fold (x : ℝ) := min x (1-x)

lemma fold_left {x : ℝ} (hx : x ∈ Ioc 0 edge) : fold x = x := by
  have h := hx.2
  unfold edge at h
  exact min_eq_left (by linarith)

lemma fold_right (x : ℝ) : fold (1-x) = fold x := by rw [fold,fold,sub_sub_cancel,min_comm]

lemma integral_fold {w : ℝ → ℝ} (hi : IntervalIntegrable w volume 0 1) :
    IntervalIntegrable (both w) volume 0 edge ∧
      (∫ x in (0:ℝ)..1, w x) = ∫ x in Ioc 0 edge, both w x := by
  have h₁ : IntervalIntegrable w volume 0 edge := hi.mono_set (by
    rw [uIcc_of_le edge_pos.le,uIcc_of_le zero_le_one]
    exact Icc_subset_Icc le_rfl (by norm_num [edge]))
  have h₂ : IntervalIntegrable w volume edge 1 := hi.mono_set (by
    rw [uIcc_of_le (show edge ≤ 1 by norm_num [edge]),uIcc_of_le zero_le_one]
    exact Icc_subset_Icc edge_pos.le le_rfl)
  have h₃ : IntervalIntegrable (fun x => w (1-x)) volume 0 edge := by
    simpa only [sub_self,show 1-edge = edge by norm_num [edge]] using (h₂.comp_sub_left 1).symm
  refine ⟨h₁.add h₃,?_⟩
  unfold both
  rw [← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,
    ← intervalIntegral.integral_of_le edge_pos.le,
    intervalIntegral.integral_add h₁ h₃,intervalIntegral.integral_comp_sub_left,
    sub_zero,show 1-edge = edge by norm_num [edge]]

end Polygon.Capacity.Side
