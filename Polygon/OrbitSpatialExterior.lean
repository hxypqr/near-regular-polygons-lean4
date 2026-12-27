import Polygon.OrbitSpatialGates
import Polygon.OrbitSpatialUnrestricted
import Polygon.OrbitSpatialEraseIntegral

/-! # Short-time trace with only one fixed exterior cutoff and isolated omissions -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)

variable (b : HilbertBasis ι ℂ Ambient)

def exteriorTrace (r : ℝ) (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    spatialTrace b (Y.cutChain r E (domain hn hR x h s) h hc hd)

theorem exterior_eq (r : ℝ) (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      Y.unrestricted b r C D x h s = Y.exteriorTrace b r hc hd x h s := by
  filter_upwards [Cone.along_arc x Y.fine.valid,Cone.along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h hv ho hh s hs
  have hA := (hv s hs).family (ho s hs) Y.confined hh
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun E _ => ?_
  exact congrArg (fun Z => (-1:ℂ)^(S \ E).card * spatialTrace b Z) (Y.pass_chain hA hc hd r E)

theorem exterior_rate (H : Y.ClearMesh r) (hc : Away C) (hd : Surrounds D C)
    (x : space N) (q : ℝ) :
    Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
      Y.exteriorTrace b r hc hd.away x h s) := by
  obtain ⟨M,hM⟩ := Y.unrestricted_rate b H hc hd x q
  refine ⟨M,?_⟩
  filter_upwards [Y.exterior_eq b r hc hd.away x,hM] with h he hm s hs
  rw [← he s hs]
  exact hm s hs

lemma gate_isolated {S E : Finset (Fin (P.n+1))} (hs : S ∈ isolatedSets P.n)
    (he : E ∈ S.powerset) {i : Fin (P.n+1)} (hi : i ∈ E) :
    Y.gate r E i = 1 ∧ Y.gate r E (previous i) = Y.exteriorMult r := by
  exact ⟨if_pos hi,if_neg (CornerCutoff.erased_isolated hs he i hi)⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
