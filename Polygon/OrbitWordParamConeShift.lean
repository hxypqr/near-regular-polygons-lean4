import Polygon.OrbitWordParamConeSlab
import Polygon.OrbitWordParamConeDifference

/-! # Changing the physical arrival slab to a fixed delay cutoff -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab
open Hexagon.Packet.Front

variable {D : ℝ} {W : Slab} {g : Gate}

def Captures.shifted (H : W.Captures D) (hs : W.Supported) (hd : W.hi < D+g.d) : Gate where
  d := g.d
  pos := g.pos
  χ := H.gate.χ
  smooth := H.gate.smooth
  plateau := H.gate.plateau
  vanishes := by
    filter_upwards [eventually_gt_nhds (show W.hi-D < g.d by linarith)] with t ht
    exact hs (D+t) (by linarith)

lemma Captures.response_shifted (H : W.Captures D) (hs : W.Supported)
    (hd : W.hi < D+g.d) (F : ℝ → ℂ) (q : ℝ) :
    response F H.gate.d H.gate.χ q = response F g.d (H.shifted hs hd).χ q := by
  let f := fun x => H.gate.χ x * phase (q*x)
  have he (t : ℝ) (ht : H.gate.d < t) : f =ᶠ[𝓝 t] fun _ => 0 := by
    filter_upwards [eventually_gt_nhds ht] with u hu
    change W.hi-D < u at hu
    change W.χ (D+u) * phase (q*u) = 0
    rw [hs _ (by linarith),zero_mul]
  have hi : H.gate.d ≤ g.d := by change W.hi-D ≤ g.d;linarith
  unfold response
  rw [intervalIntegral.integral_of_le H.gate.pos.le,intervalIntegral.integral_of_le g.pos.le,
    ← integral_indicator measurableSet_Ioc,← integral_indicator measurableSet_Ioc]
  congr 1
  apply integral_congr_ae
  filter_upwards with t
  by_cases ht : t ∈ Ioc (0:ℝ) H.gate.d
  · rw [indicator_of_mem ht,indicator_of_mem (show t ∈ Ioc (0:ℝ) g.d from ⟨ht.1,ht.2.trans hi⟩)]
    rfl
  rw [indicator_of_notMem ht]
  by_cases ht' : t ∈ Ioc (0:ℝ) g.d
  · rw [indicator_of_mem ht']
    have hdt : H.gate.d < t := lt_of_not_ge fun hh => ht ⟨ht'.1,hh⟩
    change 0 = F t * deriv f t
    rw [(he t hdt).deriv_eq]
    simp
  rw [indicator_of_notMem ht']

end Slab


end Polygon.Transfer.NormalForm.Cone
