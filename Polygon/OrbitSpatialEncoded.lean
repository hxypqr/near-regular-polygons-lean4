import Polygon.OrbitSpatialExterior
import Polygon.OrbitSpatialCyclic

/-! # Isolated omissions give legal cyclic schedules -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}


def erased (E : Finset (Fin (n+1))) (i : Fin (n+1)) : Bool := decide (i ∈ E)

lemma cuts_valid {E : Finset (Fin (n+1))} (h : Isolated E) :
    cutsValid (erased E) := by
  simp only [cutsValid,erased,ne_eq,decide_eq_true_eq]
  refine ⟨fun h₀ => ?_,fun i hi => ?_⟩
  · simpa only [previous,Fin.cases_zero] using h 0 h₀
  · simpa only [previous,Fin.cases_succ] using h i.succ hi

lemma chain_map {α β : Type} (f : α → β) (T Z : β → Operators Ambient)
    (n : ℕ) (w : Fin (n+1) → α) :
    chain (T ∘ f) (Z ∘ f) n w = chain T Z n (f ∘ w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [chain,chain,ih]
    rfl

namespace Mesh
variable (Y : Mesh P)

lemma as_link (r : ℝ) (E : Finset (Fin (P.n+1))) (T : Operators Ambient) :
    (fun i => T * Y.gate r E i) = Window.link T (Y.exteriorMult r) ∘ erased E := by
  funext i
  simp [gate,Window.link,erased]

theorem encoded_chain (r : ℝ) (E : Finset (Fin (P.n+1))) (K : Body) (h : ℝ)
    (hc : Away C) (hd : Away D) :
    Y.cutChain r E K h hc hd =
    chain (Window.link (padded K (Window.smooth K Y.W hd h P.t)) (Y.exteriorMult r))
      (Window.link (padded K (Window.smooth K Y.W hc h P.t)) (Y.exteriorMult r))
      P.n (erased E) := by
  unfold cutChain
  rw [Y.as_link,Y.as_link,chain_map,Function.comp_id]

end Mesh
end Polygon.Transfer.NormalForm.Sectors
