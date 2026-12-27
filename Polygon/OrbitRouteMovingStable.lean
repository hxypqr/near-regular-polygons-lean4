import Polygon.OrbitRouteMovingReach
import Polygon.OrbitSpatialNarrow

/-! # A common aperture and time subdivision for moving even filters

Each frozen family is valid on a full neighborhood of the reference
body. This account keeps the frozen parameter separate from the
physical one. The slacks in the reachability tests are uniform. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Filter Topology Metric Set OrbitMark OrbitFactor Tail.Fan
open Hexagon.Packet Hexagon.Packet.Spectral Cone
open scoped ContDiff
variable {n : ℕ} [NeZero n] {A : Layout n} {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {ρ ε t : ℝ}

namespace EvenFamily

def Slack (G : EvenFamily hn hR A) (t : ℝ) : Prop :=
  ∀ᶠ d in 𝓝 (0:ℝ), ∀ᶠ z in 𝓝 (0:space n), ∀ i j,
    ¬ Gap (G.m z i) (G.m z j) (t+d) → Reach (G.m z i) (G.m z j) t

variable {G : EvenFamily hn hR A}

theorem Slack.narrow (H : G.Slack t) (ht : 0 < t) (hu : t < 2*ρ) {η : ℝ} (hη : 0 < η) :
    ∃ W : Slab, W.Supported ∧ t-η < W.lo ∧ W.hi < t+η ∧
      ∀ᶠ z in 𝓝 (0:space n), Confined (G.layout z) ρ t W := by
  obtain ⟨δ,hδ,hd⟩ := ((show ∀ᶠ δ in 𝓝[>] (0:ℝ), 0 < δ from self_mem_nhdsWithin).and
    (H.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨W,hw,hl,_,hr,hf⟩ := Slab.localize ht (sub_lt_self t hη)
    (show 0 < min η (min (2*ρ-t) δ) from lt_min hη (lt_min (sub_pos.mpr hu) hδ))
  have he : W.hi < t + η ∧ W.hi < 2*ρ ∧ W.hi < t + δ := by
    have h₁ := min_le_left η (min (2*ρ-t) δ)
    have h₂ := (min_le_right η _).trans (min_le_left (2*ρ-t) δ)
    have h₃ := (min_le_right η _).trans (min_le_right (2*ρ-t) δ)
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨W,hw,hl,he.1,?_⟩
  filter_upwards [hd] with z hz
  refine ⟨he.2.1,hf.self_of_nhds,δ,?_,?_⟩
  · rw [abs_of_pos ht]; exact he.2.2
  rw [abs_of_pos ht]
  exact hz

theorem fine_of_open_cover (H : Fine hn hR A ρ ε) {U : Set Plane}
    (ho : IsOpen U) (hu : (body hn hR 0).pts ⊆ U)
    (hc : ∀ᶠ z in 𝓝 (0:space n), ∀ x ∈ U, ∑ i, (G.m z i).f x = 1) :
    ∀ᶠ z in 𝓝 (0:space n), Fine hn hR (G.layout z) ρ ε := by
  filter_upwards [G.smooth_layout H.smooth,G.inBalls H,hc,
    eventually_all.mpr (fun i => G.inBall (H.valid.self_of_nhds.1 i))] with z hs hb hz he
  refine ⟨hs,H.centers,hb,?_⟩
  filter_upwards [H.valid,contained hn hR ho hu] with p hp hp'
  exact ⟨he,fun x hx => hz x (hp' (interior_subset hx)),hp.2.2⟩

end EvenFamily

open FoldPartition

theorem Fine.stable_even_family (H : Fine hn hR A ρ ε) (T : Finset ℝ) :
    ∃ G : EvenFamily hn hR A,
      (∀ᶠ z in 𝓝 (0:space n), Fine hn hR (G.layout z) ρ ε) ∧
      ∀ t ∈ T, 0 ≤ t → G.Slack t := by
  obtain ⟨s,ht,U,ho,hu,hq⟩ := safe_cover hn hR H.smooth H.valid.self_of_nhds.2.1 T
  have hr : ∀ᶠ d in 𝓝 (0:ℝ), ∀ b ∈ s, d < b.r/2 :=
    (eventually_all_finset s).mpr fun b _ => eventually_lt_nhds (half_pos b.pos)
  obtain ⟨d,hd,hdb⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from self_mem_nhdsWithin).and
    (hr.filter_mono nhdsWithin_le_nhds)).exists
  have he : ∀ᶠ z in 𝓝 (0:space n), ∀ x ∈ U, ∑ i, (mask s z i).f x = 1 := by
    filter_upwards [hq] with z hz x hx using mask_sum s (hz x hx)
  let G : EvenFamily hn hR A :=
    ⟨mask s,d,hd,smooth_ratio s,fun z i x => ⟨ratio s i (z,x),ratio_range s _ _,rfl⟩,
      mask_support s,by
        filter_upwards [he,contained hn hR ho hu] with z hz h x hx using hz x (h hx),
      by
        filter_upwards [(eventually_all_finset s).mpr fun b _ => b.even] with z hz j x hx
        exact mask_congr s (fun b hb => hz b hb j x
          (hx.trans ((hdb b hb).trans (half_lt_self b.pos)).le)),
      by
        filter_upwards [(eventually_all_finset s).mpr fun b _ => b.constant] with z hz j x hx
        exact mask_congr s (fun b hb => hz b hb j x
          (closedBall_subset_closedBall (hdb b hb).le hx))⟩
  exact ⟨G,EvenFamily.fine_of_open_cover (G:=G) H ho hu he,fun t h h' => (ht t h).reaches h'⟩

end Polygon.Transfer.NormalForm.Sectors

