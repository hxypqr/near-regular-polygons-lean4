import Polygon.CapacityStrip

/-! A common limiting filter recovers a nonnegative convex profile on
each open side. No compactness assumption on the normalized graphs is
required. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Filter Metric
open scoped Topology NNReal

variable {F : ℕ → ℝ → ℝ} {x y : ℝ}

lemma dist_edge_lt (hx : x ∈ Ioo 0 1) : dist x edge < edge := by
  rw [Real.dist_eq,abs_lt]
  unfold edge
  obtain ⟨hl,hr⟩ := hx
  constructor <;> linarith

lemma between (hx : x ∈ Ioo 0 1) (hy : y ∈ Ioo 0 1) :
    ∃ r : ℝ, 0 < r ∧ r < edge ∧ dist x edge < r ∧ dist y edge < r := by
  obtain ⟨r,hr,h⟩ := exists_between (max_lt (dist_edge_lt hx) (dist_edge_lt hy))
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hr
  exact ⟨r,dist_nonneg.trans_lt ha,h,ha,hb⟩

lemma side_mem {r : ℝ} (hx : dist x edge < r) : x ∈ Icc (edge-r) (edge+r) := by
  rw [← Real.closedBall_eq_Icc]
  exact mem_closedBall.mpr hx.le

lemma Graph.local_bound (H : Graph F) (hx : x ∈ Ioo 0 1) :
    ∃ C, ∀ᶠ i in atTop, F i x ∈ Icc 0 C := by
  obtain ⟨r,hr,hre,hx',_⟩ := between hx hx
  obtain ⟨C,hC⟩ := H.mass r hr hre
  let d := (r-dist x edge)/2
  refine ⟨C/(2*d),?_⟩
  filter_upwards [hC] with i hi
  exact ⟨hi.nonneg _ (side_mem hx'), (le_abs_self _).trans
    (hi.abs_bound (by unfold d; linarith) (by unfold d; linarith))⟩

lemma Graph.uniform_lipschitz (H : Graph F) (hx : x ∈ Ioo 0 1) :
    ∃ (V : Set ℝ) (L : ℝ≥0), V ∈ 𝓝 x ∧ ∀ᶠ i in atTop, LipschitzOnWith L (F i) V := by
  obtain ⟨r,hr,hre,hx',_⟩ := between hx hx
  obtain ⟨C,hC⟩ := H.mass r hr hre
  let d := (r-dist x edge)/3
  exact ⟨ball edge (r-d-d),_,isOpen_ball.mem_nhds
    (mem_ball.mpr (by unfold d; linarith)),hC.mono fun _ hi =>
      hi.lipschitz (by unfold d; linarith : 0 < d)⟩

def along : Ultrafilter ℕ := Ultrafilter.of atTop

lemma along_le : (along : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop

lemma Graph.pointwise (H : Graph F) :
    ∃ h : ℝ → ℝ, ∀ x ∈ Ioo 0 1,
      0 ≤ h x ∧ Tendsto (fun i => F i x) (along : Filter ℕ) (𝓝 (h x)) := by
  have he (x : ℝ) : ∃ a : ℝ, x ∈ Ioo 0 1 →
      0 ≤ a ∧ Tendsto (fun i => F i x) (along : Filter ℕ) (𝓝 a) := by
    by_cases hx : x ∈ Ioo 0 1
    · obtain ⟨C,hC⟩ := H.local_bound hx
      have hc : ↑(along.map (fun i => F i x)) ≤ 𝓟 (Icc 0 C) := by
        rw [Ultrafilter.coe_map]
        exact tendsto_principal.mpr (hC.filter_mono along_le)
      obtain ⟨a,ha,ht⟩ := isCompact_Icc.ultrafilter_le_nhds _ hc
      rw [Ultrafilter.coe_map] at ht
      exact ⟨a,fun _ => ⟨ha.1,ht⟩⟩
    exact ⟨0,fun h => (hx h).elim⟩
  choose h hh using he
  exact ⟨h,hh⟩

lemma Graph.varying (H : Graph F) (hx : x ∈ Ioo 0 1) {a : ℝ}
    (hp : Tendsto (fun i => F i x) (along : Filter ℕ) (𝓝 a))
    {ι : Type*} {l : Filter ι} {p : ι → ℕ} {u : ι → ℝ}
    (h₁ : Tendsto p l (along : Filter ℕ)) (h₂ : Tendsto u l (𝓝 x)) :
    Tendsto (fun j => F (p j) (u j)) l (𝓝 a) := by
  obtain ⟨V,L,hV,hL⟩ := H.uniform_lipschitz hx
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := ((tendsto_iff_dist_tendsto_zero.mp h₂).const_mul (L:ℝ)).add
    (tendsto_iff_dist_tendsto_zero.mp (hp.comp h₁))
  rw [mul_zero,add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => dist_nonneg) ?_
  filter_upwards [h₁.eventually (hL.filter_mono along_le),h₂.eventually hV] with j hj hu
  exact (dist_triangle _ (F (p j) x) _).trans
    (add_le_add_left (hj.dist_le_mul _ hu _ (mem_of_mem_nhds hV)) _)

theorem Graph.extract (H : Graph F) :
    ∃ h : ℝ → ℝ, Full h ∧
      TendstoLocallyUniformlyOn F h (along : Filter ℕ) (Ioo 0 1) := by
  obtain ⟨h,hh⟩ := H.pointwise
  have hc : ConvexOn ℝ (Ioo 0 1) h := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy a b ha hb hab
    obtain ⟨r,hr,hre,hx',hy'⟩ := between hx hy
    obtain ⟨C,hC⟩ := H.mass r hr hre
    apply le_of_tendsto_of_tendsto
      (hh _ (convex_Ioo (0:ℝ) 1 hx hy ha hb hab)).2
      (((hh _ hx).2.const_smul a).add ((hh _ hy).2.const_smul b))
    filter_upwards [hC.filter_mono along_le] with i hi
    exact hi.convex.2 (side_mem hx') (side_mem hy') ha hb hab
  have hz : h edge = 0 := by
    obtain ⟨u,hu,hz⟩ := H.contact
    have he : edge ∈ Ioo (0:ℝ) 1 := by norm_num [edge]
    have ht := H.varying he (hh _ he).2 tendsto_id (hu.mono_left along_le)
    exact tendsto_nhds_unique (ht.congr' (hz.filter_mono along_le)) tendsto_const_nhds
  refine ⟨h,⟨hc,fun x hx => (hh _ hx).1,hz⟩,?_⟩
  rw [isOpen_Ioo.tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  rw [tendsto_uniformity_iff_dist_tendsto_zero]
  have he := (hc.continuousOn isOpen_Ioo).continuousAt (isOpen_Ioo.mem_nhds hx)
  have ht := (he.tendsto.comp tendsto_snd).dist
    (H.varying hx (hh _ hx).2 tendsto_fst tendsto_snd)
  rwa [dist_self] at ht

end Polygon.Capacity.Side
