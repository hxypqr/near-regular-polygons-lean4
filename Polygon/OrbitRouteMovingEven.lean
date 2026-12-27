import Polygon.OrbitRouteMovingMasks
import Polygon.OrbitSpatialFine

/-! # A jointly smooth family of even partitions for a common layout

The labels and centers used in the sector charts are unchanged. Within
a fixed tube around each moving wall the masks commute with reflection.
In a fixed disk at a moving corner each mask is spatially constant. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Metric Set OrbitMark OrbitFactor MeasureTheory Tail.Fan
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {n : ℕ} [NeZero n] {A : Layout n} {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {ρ ε : ℝ}

structure EvenFamily (hn : 3 ≤ n) (hR : Regular n R) (A : Layout n) where
  m : space n → Fin A.count → FilterMask
  radius : ℝ
  pos : 0 < radius
  smooth : ∀ i, ContDiff ℝ ∞ (fun a : space n × Plane => (m a.1 i).f a.2)
  values : ∀ z i x, ∃ y ∈ Icc (0:ℝ) 1, (m z i).f x = ↑y
  support : ∀ᶠ z in 𝓝 (0:space n), ∀ i, tsupport (m z i).f ⊆ Function.support (A.m i).f
  sum : ∀ᶠ z in 𝓝 (0:space n), ∀ x ∈ (body hn hR z).pts, ∑ i, (m z i).f x = 1
  even : ∀ᶠ z in 𝓝 (0:space n), ∀ (j : Fin n) (x : Plane), dist x (reflectSide j z x) ≤ radius →
    ∀ i, (m z i).f (reflectSide j z x) = (m z i).f x
  constant : ∀ᶠ z in 𝓝 (0:space n), ∀ j, ∀ x ∈ closedBall (point j z) radius,
    ∀ i, (m z i).f x = (m z i).f (point j z)

namespace EvenFamily
open FoldPartition

theorem exists_of_smooth (hn : 3 ≤ n) (hR : Regular n R) (hs : A.Smooth)
    (hv : ∀ y ∈ interior (body hn hR 0).pts, ∑ i, (A.m i).f y = 1) :
    Nonempty (EvenFamily hn hR A) := by
  obtain ⟨s,hu⟩ := refine_cover hn hR hs hv
  have ht : ∀ᶠ d in 𝓝 (0:ℝ), ∀ b ∈ s, d < b.r/2 :=
    (eventually_all_finset s).mpr fun b _ => eventually_lt_nhds (half_pos b.pos)
  obtain ⟨d,hd,hdb⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (ht.filter_mono nhdsWithin_le_nhds)).exists
  refine ⟨mask s,d,hd,smooth_ratio s,fun z i x => ⟨ratio s i (z,x),ratio_range s _ _,rfl⟩,
    mask_support s,?_,?_,?_⟩
  · filter_upwards [hu] with z hz x hx using mask_sum s (hz x hx)
  · filter_upwards [(eventually_all_finset s).mpr fun b _ => b.even] with z hz j x hx
    exact mask_congr s (fun b hb => hz b hb j x
      (hx.trans ((hdb b hb).trans (half_lt_self b.pos)).le))
  filter_upwards [(eventually_all_finset s).mpr fun b _ => b.constant] with z hz j x hx
  exact mask_congr s (fun b hb => hz b hb j x (closedBall_subset_closedBall (hdb b hb).le hx))

variable (G : EvenFamily hn hR A)

def layout (z : space n) : Layout n := ⟨A.count,A.c,G.m z,A.edge⟩

theorem supported : ∀ᶠ z in 𝓝 (0:space n), ∀ i, (G.layout z).supports i ⊆ A.supports i := by
  filter_upwards [G.support] with z hz i using (hz i).trans subset_closure

theorem smooth_mask (z : space n) (i : Fin A.count) : ContDiff ℝ ∞ (G.m z i).f :=
  (G.smooth i).comp (contDiff_const.prodMk contDiff_id)

theorem smooth_layout (hs : A.Smooth) : ∀ᶠ z in 𝓝 (0:space n), (G.layout z).Smooth := by
  filter_upwards [G.supported] with z hz
  exact ⟨G.smooth_mask z,fun i =>
    (show IsCompact (A.supports i) from hs.support i).of_isClosed_subset
      (isClosed_tsupport _) (hz i),G.values z⟩

theorem inBall {i : Fin A.count} {x : Plane} (h : (A.m i).InBall x ρ) :
    ∀ᶠ z in 𝓝 (0:space n), (G.m z i).InBall x ρ := by
  filter_upwards [G.support] with z hz
  filter_upwards [h] with y hy hd
  by_contra he
  exact hz i (subset_closure he) (hy hd)

theorem valid (hv : ∀ᶠ z in 𝓝 (0:space n), A.Valid (body hn hR z) (displaced z) ρ) :
    ∀ᶠ z in 𝓝 (0:space n), (G.layout z).Valid (body hn hR z) (displaced z) ρ := by
  filter_upwards [hv,G.sum,eventually_all.mpr fun i => G.inBall (hv.self_of_nhds.1 i)]
    with z hz he ha
  exact ⟨ha,fun x hx => he x (interior_subset hx),hz.2.2⟩

theorem inBalls (H : Fine hn hR A ρ ε) :
    ∀ᶠ z in 𝓝 (0:space n), ∀ i, (G.m z i).InBall (A.c i) ε :=
  eventually_all.mpr fun i => G.inBall (H.masks i)

theorem wall_disks : ∀ᶠ z in 𝓝 (0:space n), ∀ j, ∀ q : Plane, reflectSide j z q = q →
    ∀ x ∈ closedBall q (G.radius/2), ∀ i, (G.m z i).f (reflectSide j z x) = (G.m z i).f x := by
  filter_upwards [G.even] with z hz j q hq x hx
  apply hz
  have he : dist (reflectSide j z x) (reflectSide j z q) = dist x q :=
    (Shear.Path.mirrorIso z j).dist_eq x q
  rw [hq] at he
  linarith [dist_triangle x q (reflectSide j z x),dist_comm q (reflectSide j z x),
    mem_closedBall.mp hx]

end EvenFamily

theorem Fine.even_family (H : Fine hn hR A ρ ε) : Nonempty (EvenFamily hn hR A) :=
  EvenFamily.exists_of_smooth hn hR H.smooth H.valid.self_of_nhds.2.1

end Polygon.Transfer.NormalForm.Sectors

