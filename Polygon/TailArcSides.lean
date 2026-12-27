import Polygon.TailArcStraight
import Polygon.TailArcNormals
import Polygon.TailArcMoments
import Polygon.TailArcMixedSample

/-! # A common geometric model on every sufficiently short marked arc

All arc parameters come from the actual perturbed vertices and supporting
lines. The constants control area, perimeter and the quadratic fan term
simultaneously, throughout a fixed neighbourhood of the regular marking. -/
noncomputable section
namespace Polygon.Tail
open Set Filter Topology Real MeasureTheory OrbitMark OrbitFactor CornerRate Erosion
open Fan

variable {n : ℕ} [NeZero n] {R : Body} {Ξ : Type} [MeasurableSpace Ξ]
    {L : Law Ξ} {a : ℝ}

def arcBound (hn : 3 ≤ n) (hR : Regular n R) :=
  max (fanBound n) (max (area (body hn hR 0)+1) (perimeter (body hn hR 0)+1))

lemma arc_bounds (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ p in 𝓝 (0:space n), area (body hn hR p) ≤ arcBound hn hR ∧
      perimeter (body hn hR p) ≤ arcBound hn hR := by
  have h₁ := (area_contDiffAt hn hR).continuousAt
  have h₂ := (Fan.perimeter_smooth hn hR).continuousAt
  filter_upwards [h₁.eventually (ge_mem_nhds (lt_add_one _)),
    h₂.eventually (ge_mem_nhds (lt_add_one _))] with p hp hq
  exact ⟨hp.trans ((le_max_left _ _).trans (le_max_right _ _)),
    hq.trans ((le_max_right _ _).trans (le_max_right _ _))⟩

set_option maxHeartbeats 1100000 in
theorem arc_sides (hn : 3 ≤ n) (hR : Regular n R) (B : Motion L)
    (ht : ProjectionTail L) (ha : a < regularCut n) :
    ∀ᶠ x in 𝓝 (0:space n), Nonempty (Sides L (path hn hR x) n a (arcBound hn hR)) := by
  filter_upwards [short_segments (Fan.normal_data hn hR),
    short_segments (Fan.normal_cutoff hn ha),
    short_segments ((Fan.delta_limit hn).eventually (gaps_near_turn hn)),
    short_segments (Fan.perimeter_sum hn hR),short_segments (arc_bounds hn hR)]
    with x hN hcut hg hp hb
  let p := fun s : ℝ => s • x
  let θ := fun s => Fan.theta (p s)
  let δ := fun s => Fan.delta (p s)
  have hc : fanBound n ≤ arcBound hn hR := le_max_left _ _
  refine ⟨{
    side := fun s i => dist (displaced (p s) i) (displaced (p s) (i+1))
    left := fun s i => δ s (i-1)
    right := δ
    height := fun s i ω => CornerRate.support (L.path ω) (θ s i)
    width := fun s ω i => edgeWidth (CornerRate.support (L.path ω)) (θ s i) (δ s (i-1)) (δ s i)
    outer := fun s ω => fanSum (θ s) (δ s) (L.path ω)
    nonneg := (fanBound_nonneg hn).trans hc
    area_le := fun s hs => (hb s hs).1
    perimeter_le := fun s hs => (hb s hs).2
    perimeter_eq := hp
    side_pos := fun s hs => (hN s hs).side_pos
    cutoff := fun s hs i => (hcut s hs i).le
    height_int := fun s _ i => B.height_integrable (θ s i)
    height_mean := fun s _ i => B.height_mean ht (θ s i)
    outer_int := fun s _ => B.fanSum_integrable (θ s) (δ s)
    bounds := fun s hs => B.fan_bounds hn (θ s) (δ s) (hg s hs) hc
    contacts := ?_
    mixed := ?_
  }⟩
  · intro s hs
    have h := hN s hs
    filter_upwards [B.fan_contacts h.order] with ω he c r hr hsub i
    right
    have H := he c r hr hsub i
    rw [Cyclic.left,Cyclic.right,h.prev,add_comm (edgeOffset _ _ _ _)] at H
    exact H
  intro s hs b hbp
  filter_upwards with ω hw
  exact (hN s hs).sample_mixed L.path ω (B.compact ω) ⟨_,L.origin ω⟩ hbp.le hw

end Polygon.Tail
