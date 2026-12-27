import Polygon.CapacityInterior

/-! From convergence at fixed interior points to uniform convergence
on moving bodies. The compact limit is covered by balls centred at
interior points so convergence at the moving vertices is unnecessary. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Filter Metric Set
open scoped NNReal Topology

variable {Q : ℕ → Body} {R : Body} {g : ℕ → Plane → ℝ} {f : Plane → ℝ}
    {C L : ℝ≥0}

lemma Near.at_point (h : Near Q R) {p : Plane} (hp : p ∈ interior R.pts) :
    ∀ᶠ i in atTop, p ∈ interior (Q i).pts :=
  (h.inside isCompact_singleton (singleton_subset_iff.mpr hp)).mono
    fun _ hi => hi (mem_singleton p)

lemma Near.limit_lip (h : Near Q R)
    (hg : ∀ᶠ i in atTop, LipschitzOnWith C (g i) (interior (Q i).pts))
    (ht : ∀ x ∈ interior R.pts, Tendsto (fun i => g i x) atTop (𝓝 (f x))) :
    LipschitzOnWith C f (interior R.pts) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply le_of_tendsto ((ht x hx).dist (ht y hy))
  filter_upwards [hg,h.at_point hx,h.at_point hy] with i hi h₁ h₂
  exact hi.dist_le_mul _ h₁ _ h₂

lemma Near.inner_net (h : Near Q R) {r : ℝ} (hr : 0 < r) :
    ∃ s : Finset (interior R.pts), ∀ᶠ i in atTop,
      (Q i).pts ⊆ ⋃ y ∈ s, ball (y : Plane) r := by
  let U := fun y : interior R.pts => ball (y : Plane) r
  have hc : R.pts ⊆ ⋃ y, U y := by
    intro x hx
    have hm : x ∈ closure (interior R.pts) := by
      rw [R.convex.closure_interior_eq_closure_of_nonempty_interior R.inside]
      exact subset_closure hx
    obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hm _ hr
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,mem_ball.mpr hxy⟩
  obtain ⟨s,hs⟩ := R.compact.elim_finite_subcover U (fun _ => isOpen_ball) hc
  obtain ⟨d,hd,hsub⟩ := R.compact.exists_thickening_subset_open
    (isOpen_iUnion fun y => isOpen_iUnion fun _ => isOpen_ball) hs
  exact ⟨s,(h.outside hd).mono fun _ hi => hi.trans hsub⟩

lemma Near.uniform_inside (h : Near Q R)
    (hg : ∀ᶠ i in atTop, LipschitzOnWith C (g i) (interior (Q i).pts))
    (hf : LipschitzWith L f)
    (ht : ∀ x ∈ interior R.pts, Tendsto (fun i => g i x) atTop (𝓝 (f x)))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ x ∈ interior (Q i).pts, dist (g i x) (f x) < ε := by
  let B : ℝ := C + (L:ℝ) + 1
  have hB : 0 < B := by unfold B; positivity
  obtain ⟨s,hs⟩ := h.inner_net (div_pos (half_pos hε) hB)
  have hs' : ∀ᶠ i in atTop, ∀ y ∈ s, y.val ∈ interior (Q i).pts ∧
      dist (g i y.val) (f y.val) < ε/2 := by
    apply (eventually_all_finset s).mpr
    exact fun y _ => (h.at_point y.property).and (Metric.tendsto_nhds.mp
      (ht y.val y.property) _ (half_pos hε))
  filter_upwards [hs,hs',hg] with i hi hn hl x hx
  obtain ⟨y,hy,hm⟩ := mem_iUnion₂.mp (hi (interior_subset hx))
  obtain ⟨hy',he⟩ := hn y hy
  have hxy := (lt_div_iff₀ hB).mp (mem_ball.mp hm)
  rw [show B = (C:ℝ) + (L:ℝ) + 1 from rfl] at hxy
  have hd := hf.dist_le_mul y.val x
  rw [dist_comm y.val x] at hd
  linarith [dist_triangle (g i x) (g i y.val) (f x),
    dist_triangle (g i y.val) (f y.val) (f x),hl.dist_le_mul x hx _ hy',
    dist_nonneg (x := x) (y := y.val)]

end Polygon.Capacity.Dirichlet
