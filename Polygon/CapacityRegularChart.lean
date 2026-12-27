import Polygon.CapacityQuotientPatch

/-! A regular supporting patch includes either an interior region
or a strip in which the common normal distance is factored out. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Set
open scoped Topology NNReal

variable {p : Plane} {u w : Plane → ℝ} {c : ℝ} {L : ℝ≥0}

def RegularChart (u w : Plane → ℝ) (p : Plane) (c : ℝ) (L : ℝ≥0) : Prop :=
  ∃ (s : Set Plane) (a b d : Plane → ℝ), s ∈ 𝓝 p ∧
    LipschitzOnWith L a s ∧ LipschitzOnWith L b s ∧
    ∀ q ∈ s, d q ≠ 0 ∧ u q = d q * a q ∧ w q = d q * b q ∧
      |a q| ≤ L ∧ |b q| ≤ L ∧ c ≤ |b q|

def regularBound (c : ℝ) (L : ℝ≥0) := (2 * (L:ℝ)^2 / c^2).toNNReal

lemma RegularChart.local_bound (H : RegularChart u w p c L) (hc : 0 < c) :
    ∃ s ∈ 𝓝 p, LipschitzOnWith (regularBound c L) (fun q => u q / w q) s := by
  obtain ⟨s,a,b,d,hs,ha,hb,he⟩ := H
  refine ⟨s,hs,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  obtain ⟨h₁,h₂,h₃,_,_,hx'⟩ := he x hx
  obtain ⟨h₄,h₅,h₆,ha',hb',hy'⟩ := he y hy
  have hn : b x ≠ 0 := abs_pos.mp (hc.trans_le hx')
  have hm : b y ≠ 0 := abs_pos.mp (hc.trans_le hy')
  rw [h₂,h₃,h₅,h₆,mul_div_mul_left _ _ h₁,mul_div_mul_left _ _ h₄,Real.dist_eq,
    show a x / b x - a y / b y =
      ((a x - a y)*b y - (b x - b y)*a y)/(b x*b y) by field_simp; ring,
    abs_div,abs_mul,regularBound,Real.coe_toNNReal _ (by positivity)]
  have hA := ha.dist_le_mul x hx y hy
  have hB := hb.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hA hB
  calc
    _ ≤ (L * dist x y * L + L * dist x y * L) / c^2 := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
      · refine (abs_sub _ _).trans (add_le_add ?_ ?_)
        · rw [abs_mul]
          exact mul_le_mul hA hb' (abs_nonneg _) (by positivity)
        · rw [abs_mul]
          exact mul_le_mul hB ha' (abs_nonneg _) (by positivity)
      rw [sq]
      exact mul_le_mul hx' hy' hc.le (abs_nonneg _)
    _ = _ := by ring

end Polygon.Capacity.Dirichlet
