import Polygon.OrbitSpatialCost

/-! # Recover the full support projection on the right of a partition multiplier -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


def Layout.supportMask (A : Layout N) (i : Fin A.count) : FilterMask where
  f := (A.supports i).indicator (fun _ => (1:ℂ))
  measurable := (measurable_const.indicator (isClosed_tsupport _).measurableSet).aestronglyMeasurable
  bounded := by
    filter_upwards with x
    by_cases hx : x ∈ A.supports i <;> simp [hx]

lemma Layout.supportMask_norm (A : Layout N) (i : Fin A.count) :
    ‖(A.supportMask i).multiplier‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (A.supportMask i).clip_le

lemma Layout.absorb_support (A : Layout N) (i : Fin A.count) :
    (A.m i).multiplier * (A.supportMask i).multiplier = (A.m i).multiplier := by
  ext1 v
  change (A.m i).clip ((A.supportMask i).clip v) = (A.m i).clip v
  apply Lp.ext
  filter_upwards [(A.m i).clip_ae ((A.supportMask i).clip v),
    (A.supportMask i).clip_ae v,(A.m i).clip_ae v] with x h h' h''
  rw [h,h',h'']
  by_cases hx : x ∈ A.supports i
  · simp [supportMask,hx]
  have hz : (A.m i).f x = 0 := by
    by_contra ha
    exact hx (subset_closure (show x ∈ Function.support (A.m i).f from ha))
  simp [hz]

end Polygon.Transfer.NormalForm.Sectors
