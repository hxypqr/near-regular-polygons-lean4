import Polygon.CapacityHelmChart
import Polygon.CapacityBoundaryGlue
import Polygon.CapacityCornerAway

/-! Combine the interior and flat patches with common constants. -/

noncomputable section
namespace Polygon.Strict.Helm
open Real MeasureTheory Filter Topology Metric Set Capacity.Dirichlet Capacity.Corner
open scoped NNReal

variable {K A : Body} {p : Plane} {ρ m B M : ℝ} {f w : Plane → ℝ} {L D : ℝ≥0}

lemma chart_weaken {c c' : ℝ} (h : RegularChart f w p c L)
    (hd : L ≤ D) (hc : c' ≤ c) : RegularChart f w p c' D := by
  obtain ⟨s,a,b,d,hs,ha,hb,ho⟩ := h
  refine ⟨s,a,b,d,hs,ha.weaken hd,hb.weaken hd,?_⟩
  intro q hq
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := ho q hq
  exact ⟨h₁,h₂,h₃,h₄.trans (by exact_mod_cast hd),h₅.trans (by exact_mod_cast hd),hc.trans h₆⟩

lemma constants (A : Body) (L : ℝ≥0) :
    ∃ (B : ℝ) (D : ℝ≥0), L ≤ D ∧ (∀ x ∈ A.pts, ∀ y ∈ A.pts, dist x y ≤ B) ∧
      ∀ {K : Body} {f : Plane → ℝ} {M : ℝ}, K.pts ⊆ A.pts → Mode K f L M →
        ∀ q ∈ K.pts, |f q| ≤ D := by
  obtain ⟨b,hb⟩ := A.compact.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨z,hz⟩ := A.nonempty
  have h : 0 ≤ b := (norm_nonneg _).trans (hb z hz)
  let q := (b+1) • axis 0
  have hq : ‖q‖ = b+1 := by
    unfold q
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ b+1)]
    simp [axis]
  have hu : q ∉ A.pts := fun h' => (lt_add_one _).not_ge (hq ▸ (show ‖q‖ ≤ b from hb _ h'))
  refine ⟨b+b,max L (L*(b+(b+1))).toNNReal,le_max_left _ _,?_,?_⟩
  · exact fun x hx y hy => (dist_le_norm_add_norm x y).trans (add_le_add (hb x hx) (hb y hy))
  intro K f M ha hf p hp
  have hh := hf.lip.dist_le_mul p q
  rw [hf.zero _ (fun h => hu (ha (interior_subset h))),dist_zero_right,Real.norm_eq_abs] at hh
  have ht : dist p q ≤ b+(b+1) :=
    (dist_le_norm_add_norm _ _).trans (add_le_add (hb _ (ha hp)) hq.le)
  refine (hh.trans (mul_le_mul_of_nonneg_left ht L.coe_nonneg)).trans ?_
  rw [NNReal.coe_max]
  exact (Real.le_coe_toNNReal _).trans (le_max_right _ _)

lemma deep (hp : p ∈ interior K.pts)
    (h : ∀ x ∈ frontier K.pts, ρ/8 ≤ dist p x) :
    ∀ q ∈ ball p (ρ/16), Core K (ρ/16) q := by
  have hs : ball p (ρ/8) ⊆ K.pts := by
    intro x hx
    by_contra hh
    obtain ⟨y,hy,hy'⟩ := Capacity.Side.boundary_point (interior_subset hp) hh
    have he := dist_add_dist_of_mem_segment hy'
    linarith [mem_ball.mp hx,h y hy,dist_comm p x,dist_nonneg (x:=y) (y:=x)]
  intro q hq y hy
  apply interior_maximal hs isOpen_ball
  rw [mem_ball]
  linarith [mem_ball.mp hq,mem_ball.mp hy,dist_triangle y q p]

theorem patch (hρ : 0 < ρ) (hf : Mode K f L M) (hw : Mode K w L M)
    (hp : ∀ p ∈ interior K.pts, 0 < w p)
    (hm : 0 < m) (hl : Lower K (ρ/16) w m) (hd : L ≤ D)
    (hf' : ∀ q ∈ K.pts, |f q| ≤ D) (hw' : ∀ q ∈ K.pts, |w q| ≤ D)
    (hi : p ∈ interior K.pts)
    (hs : ∀ x ∈ frontier K.pts, dist p x < ρ/8 → ∃ v, Wall K x v ρ) :
    RegularChart f w p (min m (baseCost m ρ)) (max D (fieldCost L M ρ)) := by
  by_cases hh : ∀ x ∈ frontier K.pts, ρ/8 ≤ dist p x
  · apply chart_weaken (L:=D) (c:=m) _ (le_max_left _ _) (min_le_left _ _)
    refine ⟨ball p (ρ/16),f,w,fun _ => 1,ball_mem_nhds _ (by positivity),
      hf.lip.lipschitzOnWith.weaken hd,hw.lip.lipschitzOnWith.weaken hd,?_⟩
    intro q hq
    have he := deep hi hh q hq
    have hq' := interior_subset (he (mem_ball_self (by positivity)))
    exact ⟨one_ne_zero,(one_mul _).symm,(one_mul _).symm,hf' _ hq',hw' _ hq',
      (hl q he).trans (le_abs_self _)⟩
  push Not at hh
  obtain ⟨x,hx,hh⟩ := hh
  obtain ⟨v,W⟩ := hs x hx hh
  exact chart_weaken (W.chart hρ hf hw hp hm hl ⟨hi,hh⟩) (le_max_right _ _) (min_le_right _ _)

end Polygon.Strict.Helm
