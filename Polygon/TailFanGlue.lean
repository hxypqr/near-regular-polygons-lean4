import Polygon.Basic

/-! A finite closed cover preserves a common Lipschitz constant. -/

namespace Polygon.Tail.Fan

open Set Filter Topology
open scoped NNReal

/-- At any fixed point all sufficiently close points belong to a common piece
with it. Propagate this estimate along the segment between two arbitrary
points, without requiring any convexity of the pieces. -/
theorem glue {n : ℕ} (s : Fin n → Set Plane) (f : Plane → Plane) (L : ℝ≥0)
    (hc : ∀ i, IsClosed (s i)) (hu : (⋃ i, s i) = univ)
    (hl : ∀ i, LipschitzOnWith L f (s i)) : LipschitzWith L f := by
  have radial (p : Plane) :
      ∀ᶠ q in 𝓝 p, dist (f q) (f p) ≤ (L : ℝ) * dist q p := by
    have h : ∀ᶠ q in 𝓝 p, ∀ i, q ∈ s i → p ∈ s i := by
      refine eventually_all.mpr ?_
      intro i
      by_cases hi : p ∈ s i
      · exact Eventually.of_forall fun _ _ => hi
      have hn : (s i)ᶜ ∈ 𝓝 p := (hc i).isOpen_compl.mem_nhds hi
      filter_upwards [hn] with q hq
      exact fun hh => False.elim (hq hh)
    filter_upwards [h] with q hq
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show q ∈ ⋃ i, s i by rw [hu]; exact mem_univ _)
    exact (hl i).dist_le_mul q hi p (hq i hi)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro p
    apply tendsto_iff_dist_tendsto_zero.mpr
    have hh : Tendsto (fun q => (L : ℝ) * dist q p) (𝓝 p) (𝓝 0) := by
      simpa using (show Continuous (fun q => (L : ℝ) * dist q p) by fun_prop).tendsto p
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh
      (Eventually.of_forall fun _ => dist_nonneg) (radial p)
  apply LipschitzWith.of_dist_le_mul
  intro y x
  let g : ℝ → Plane := fun t => x + t • (y - x)
  have hg : Continuous g := by unfold g; fun_prop
  let S := {t : ℝ | dist (f (g t)) (f x) ≤ (L : ℝ) * (t * dist y x)}
  have hS : IsClosed S := isClosed_le
    ((hf.comp hg).dist continuous_const) (by fun_prop)
  have h0 : (0 : ℝ) ∈ Icc 0 1 ∩ S := by simp [S, g]
  obtain ⟨t, ht, hm⟩ :=
    (isCompact_Icc.inter_right hS).exists_isMaxOn ⟨0, h0⟩ continuousOn_id
  have ht' : dist (f (g t)) (f x) ≤ (L : ℝ) * (t * dist y x) := ht.2
  rcases ht.1.2.eq_or_lt with h1 | h1
  · subst t
    have he : g 1 = y := by unfold g; rw [one_smul, add_comm, sub_add_cancel]
    simpa only [he, one_mul] using ht'
  have hinc := (show Tendsto g (𝓝[>] t) (𝓝 (g t)) from
    hg.continuousWithinAt).eventually (radial (g t))
  have hh : ∀ᶠ u in 𝓝[>] t, t < u ∧ u < 1 ∧
      dist (f (g u)) (f (g t)) ≤ (L : ℝ) * dist (g u) (g t) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1),
      hinc] with u h k l
    exact ⟨h, k, l⟩
  obtain ⟨u, hu1, hu2, hu3⟩ := hh.exists
  have he : dist (g u) (g t) = (u - t) * dist y x := by
    rw [dist_eq_norm, show g u - g t = (u - t) • (y - x) by unfold g; module,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hu1.le), dist_eq_norm]
  rw [he] at hu3
  have hus : u ∈ S := by
    change dist (f (g u)) (f x) ≤ (L : ℝ) * (u * dist y x)
    linarith only [ht', hu3, dist_triangle (f (g u)) (f (g t)) (f x)]
  exact False.elim (hu1.not_ge (hm (show u ∈ Icc 0 1 ∩ S from
    ⟨⟨ht.1.1.trans hu1.le, hu2.le⟩, hus⟩)))

end Polygon.Tail.Fan

