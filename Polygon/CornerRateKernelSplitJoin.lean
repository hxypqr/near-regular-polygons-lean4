import Polygon.CornerRateKernelSplitEvents
import Polygon.CornerRateKernelSplitFactors
import Polygon.CornerRateKernelSplitPaths

/-! Subdividing the path at the split point is an exact identity on
continuous functions, including the meeting time. -/
noncomputable section
namespace Polygon.CornerRate.Kernel.Split
open Set MeasureTheory Filter Topology Real ProbabilityTheory Construction
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {s t : ℝ} (hs : 0 < s) (ht : 0 < t)

lemma split_position (x y : Plane) (p : Construction.Pair) :
    splitPoint s t x y ((cut hs ht).normal p) =
      x + (cut hs ht).a • (y-x) + √(2*(s+t)) •
        (planar p (cut hs ht).point - (cut hs ht).a • planar p endpoint) := by
  rw [splitPoint, coeff_mid hs ht, mul_smul, Cut.normal_apply, Cut.mixed]
  rfl

lemma split_first (x y : Plane) (p : Construction.Pair) (u : T) :
    track (s+t) x y (bridge p) ((cut hs ht).before u) =
      track s x (splitPoint s t x y ((cut hs ht).normal p)) (bridge ((cut hs ht).firstPair p)) u := by
  rw [track, track, coeff_first hs ht, mul_smul, Cut.bridge_first, split_position]
  let c := cut hs ht
  change x + (c.a*u.val) • (y-x) + √(2*(s+t)) •
    (planar p (c.before u) - (c.a*u.val) • planar p endpoint) = _
  module

lemma split_second (x y : Plane) (p : Construction.Pair) (u : T) :
    track (s+t) x y (bridge p) ((cut hs ht).after u) =
      track t (splitPoint s t x y ((cut hs ht).normal p)) y (bridge ((cut hs ht).secondPair p)) u := by
  rw [track, track, coeff_second hs ht, mul_smul, Cut.bridge_second, split_position]
  let c := cut hs ht
  change x + (c.a+c.b*u.val) • (y-x) + √(2*(s+t)) •
    (planar p (c.after u) - (c.a+c.b*u.val) • planar p endpoint) = _
  have hb : c.b = 1 - c.a := by linarith [c.total]
  rw [hb]
  module

lemma subdivide (K : Body) (x y : Plane) :
    survives K (s+t) x y = (cut hs ht).triple ⁻¹' joint K s t x y := by
  ext p
  let c := cut hs ht
  let z := splitPoint s t x y (c.normal p)
  change (∀ u, track (s+t) x y (bridge p) u ∈ interior K.pts) ↔
    (∀ u, track s x z (bridge (c.firstPair p)) u ∈ interior K.pts) ∧
    (∀ u, track t z y (bridge (c.secondPair p)) u ∈ interior K.pts)
  constructor
  · intro h
    constructor
    · intro u
      exact (split_first hs ht x y p u) ▸ h (c.before u)
    intro u
    exact (split_second hs ht x y p u) ▸ h (c.after u)
  rintro ⟨hl, hr⟩ u
  rcases c.cover u with ⟨v, rfl⟩ | ⟨v, rfl⟩
  · exact (split_first hs ht x y p v).symm ▸ hl v
  exact (split_second hs ht x y p v).symm ▸ hr v

end Polygon.CornerRate.Kernel.Split

