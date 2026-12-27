import Polygon.OrbitRouteTransport
import Polygon.OrbitRouteFlatDisk
import Polygon.OrbitShearRayStable
import Polygon.OrbitSpatialCost

/-! # Centers for an even refinement of a spatial partition

Each center follows its stratum: stationary in the interior, affine along
an open side, and following the marked vertex at a corner. An inactive
mirror or vertex is uniformly separated from the moving center. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.FoldPartition
open Real Filter Topology Metric Set OrbitMark OrbitFactor Shear.Billiard
open scoped ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {x : Plane} {A : Layout n} {ρ : ℝ}

lemma active_of_fixed (H : Arena (0:space n) K) {i : Fin n}
    (h : reflectSide i 0 x = x) : face 0 i x = 1 := by
  have hm : (1/2:ℝ) • point i 0 + (1/2:ℝ) • point (i+1) 0 ∈ edge 0 i :=
    ⟨1/2,1/2,by norm_num,by norm_num,by norm_num,rfl⟩
  have hs := H.mirror_face hm x
  rw [h] at hs
  linarith

lemma following (H : Arena (0:space n) K) (hx : x ∈ K.pts) :
    ∃ c : space n → Plane, ContDiff ℝ ∞ c ∧ c 0 = x ∧
      (∀ i, reflectSide i 0 x = x → ∀ z, reflectSide i z (c z) = c z) ∧
      (∀ i, x = point i 0 → ∀ z, c z = point i z) := by
  by_cases h : ∃ i : Fin n, x = point i 0
  · obtain ⟨i,rfl⟩ := h
    refine ⟨point i,contDiff_const.add (read i).contDiff,rfl,
      fun _ he => Contacts.vertex_fixed H (active_of_fixed H he),?_⟩
    intro j hj z
    rw [H.injective hj]
  push Not at h
  by_cases hi : x ∈ interior K.pts
  · exact ⟨fun _ => x,contDiff_const,rfl,
      fun i he => False.elim (((H.strict x).mp hi i).ne (active_of_fixed H he)),
      fun i he => False.elim (h i he)⟩
  obtain ⟨i,he⟩ := H.frontier_side ⟨subset_closure hx,hi⟩ h
  obtain ⟨a,b,ha,hb,hab,he'⟩ := he
  refine ⟨fun z => a • point i z + b • point (i+1) z,by unfold point;fun_prop,he',?_,
    fun j hj => False.elim (h j hj)⟩
  intro j hj z
  by_cases hij : i = j
  · subst j
    exact reflect_fixed (i:=i) ⟨a,b,ha,hb,hab,rfl⟩
  exact ((H.hit_strict hij ⟨a,b,ha,hb,hab,he'⟩).ne (active_of_fixed H hj)).elim

omit [NeZero n] in
lemma separate {a b : space n → Plane} (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (he : a 0 = b 0 → ∀ z, a z = b z) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (0:space n), a z = b z ∨ 4*r ≤ dist (a z) (b z) := by
  by_cases h : a 0 = b 0
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun z => .inl (he h z)
  filter_upwards [(eventually_lt_nhds (show (0:ℝ) < dist (a 0) (b 0)/4 by
    have := dist_pos.mpr h; positivity)).filter_mono nhdsWithin_le_nhds] with r hr
  filter_upwards [(ha.dist hb).eventually (lt_mem_nhds (show 4*r < dist (a 0) (b 0) by
    linarith))] with z hz using Or.inr hz.le

structure Node (A : Layout n) where
  tag : Fin A.count
  c : space n → Plane
  smooth : ContDiff ℝ ∞ c
  r : ℝ
  pos : 0 < r
  safe : closedBall (c 0) (2*r) ⊆ Function.support (A.m tag).f
  walls : ∀ᶠ z in 𝓝 (0:space n), ∀ i, reflectSide i z (c z) = c z ∨
    4*r ≤ dist (reflectSide i z (c z)) (c z)
  tips : ∀ᶠ z in 𝓝 (0:space n), ∀ i, c z = point i z ∨ 4*r ≤ dist (c z) (point i z)

omit [NeZero n] in
lemma active_mask (hs : A.Smooth) (hv : ∀ y ∈ interior K.pts, ∑ i, (A.m i).f y = 1)
    (hx : x ∈ K.pts) : ∃ i, (A.m i).f x ≠ 0 := by
  have ht : x ∈ closure (interior K.pts) := by
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
    exact subset_closure hx
  have he : ∑ i, (A.m i).f x = 1 :=
    closure_minimal (t:={y | ∑ i, (A.m i).f y = 1}) (fun y hy => hv y hy)
      (isClosed_eq (continuous_finsetSum _ fun i _ => (hs.smooth i).continuous)
        continuous_const) ht
  by_contra! h
  simp [h] at he

theorem node_at (H : Arena (0:space n) K) (hx : x ∈ K.pts) (hs : A.Smooth)
    (hv : ∀ y ∈ interior K.pts, ∑ i, (A.m i).f y = 1) :
    ∃ b : Node A, b.c 0 = x := by
  obtain ⟨c,hc,rfl,hw,ht⟩ := following H hx
  obtain ⟨i,hi⟩ := active_mask hs hv hx
  obtain ⟨d,hd,hdi⟩ := Metric.mem_nhds_iff.mp ((hs.smooth i).continuous.continuousAt.eventually
    (isClosed_singleton.isOpen_compl.mem_nhds
      (show (A.m i).f (c 0) ∈ ({0}:Set ℂ)ᶜ from hi)))
  have hw' := eventually_all.mpr (fun j => separate
    (point_continuous H.size j hc.continuous.continuousAt) hc.continuous.continuousAt (hw j))
  have ht' := eventually_all.mpr (fun j => separate hc.continuous.continuousAt
    (point_smooth (n:=n) j).continuousAt (ht j))
  obtain ⟨r,hr,hdr,hrw,hrt⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (((eventually_lt_nhds (show 0 < d/2 by positivity)).filter_mono nhdsWithin_le_nhds).and (hw'.and ht'))).exists
  refine ⟨⟨i,c,hc,r,hr,?_,eventually_all.mpr hrw,eventually_all.mpr hrt⟩,rfl⟩
  intro y hy
  exact hdi (mem_ball.mpr (by linarith [mem_closedBall.mp hy]))

end Polygon.Transfer.NormalForm.Sectors.FoldPartition

