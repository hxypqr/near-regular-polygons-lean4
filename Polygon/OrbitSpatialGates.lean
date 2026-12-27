import Polygon.OrbitSpatialPass
import Polygon.OrbitSpatialPlug

/-! # A common exterior multiplier at all cuts that remain in the chain -/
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


def exteriorMult (r : ℝ) : Operators Ambient :=
  ∑ j, Y.farMask r j • (Y.A.m j).multiplier

def gate (r : ℝ) (E : Finset (Fin (P.n+1))) (i : Fin (P.n+1)) : Operators Ambient :=
  if i ∈ E then 1 else Y.exteriorMult r

variable {s : ℝ} {T : Cutoff → Fin Y.A.count → Operators Ambient}

theorem pass_sum (H : Family K Y.A.m Y.W h P.t T) (hc : Away C)
    (r : ℝ) (E : Finset (Fin (P.n+1))) (i : Fin (P.n+1)) :
    ∑ j, Y.passMask r E i j • T C j =
      padded K (Window.smooth K Y.W hc h P.t) * Y.gate r E i := by
  simp_rw [H.slab_eq hc]
  by_cases hi : i ∈ E
  · simp only [gate,passMask,if_pos hi,one_smul,mul_one]
    exact (H.sum_identity _).symm
  simp only [gate,passMask,if_neg hi,exteriorMult,Finset.mul_sum,mul_smul_comm]

def cutChain (r : ℝ) (E : Finset (Fin (P.n+1))) (K : Body) (h : ℝ)
    (hc : Away C) (hd : Away D) : Operators Ambient :=
  chain (fun i => padded K (Window.smooth K Y.W hd h P.t) * Y.gate r E i)
    (fun i => padded K (Window.smooth K Y.W hc h P.t) * Y.gate r E i) P.n id

theorem pass_chain (H : Family K Y.A.m Y.W h P.t T) (hc : Away C) (hd : Away D)
    (r : ℝ) (E : Finset (Fin (P.n+1))) :
    layers (T D) (T C) P.n (Y.passMask r E) = Y.cutChain r E K h hc hd :=
  layers_chain id _ (Y.pass_sum H hd r E) (Y.pass_sum H hc r E)

end Mesh
end Polygon.Transfer.NormalForm.Sectors
