import Polygon.OrbitSpatialWaveTrial
import Polygon.OrbitSpatialWaveReturn
import Polygon.OrbitSpatialPropagationTest

/-! # Reduction to a sequence of one-slot approximations and a final test -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}

open Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped ContDiff

def TrialPair (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (Z : Slab) (hc : Away C) (hd : Away D) (z : space N) (h : ℝ)
    (G : Coherent.Profile) (b a ρ q M r : ℝ) (i : Fin (m+4)) :=
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  let F := Y.gates S w
  let K := body hn hR z
  let T := Y.passes Z hc hd K h S
  let U := Y.screensAt S w ha z h
  let tr := Retained z K ρ (h^angleExponent (m+3)) (passage ha (elapsed P S) i) b a
  (∀ p ξ, ‖p‖ ≤ r → tr p (-ξ) → ∃ y,
    Trial (M*h^q) (returnList (CutOrder.follow ha (CutOrder.front F T) i)) (G.scaled h p ξ) y ∧
      ‖adjoint (CutOrder.front F T k) y‖ ≤ M*h^q) ∧
  (∀ p ξ, ‖p‖ ≤ r → tr p ξ → ∃ y,
    Trial (M*h^q) (CutOrder.follow ha (back F T) i) (G.scaled h p ξ) y ∧
      ‖(Y.barriers S w (previous j) * T j * (U i).multiplier) y‖ ≤ M*h^q)

variable {ha : A.card = m+4} {hc : Away C} {hd : Away D} {r b a ρ h q M B : ℝ}
    {z : space N} {G : Coherent.Profile} {i : Fin (m+4)}

set_option maxHeartbeats 650000 in
theorem TrialPair.terminal (hh : 0 < h) (hm : 0 ≤ M) (hb : 0 ≤ B)
    (ht : ∀ l, ‖Y.passes Z hc hd (body hn hR z) h S l‖ ≤ B)
    (H : Y.TrialPair S w ha Z hc hd z h G b a ρ q M r i) :
    Y.TerminalPair S w ha Z hc hd z h G b a ρ q ((B+1)^(P.n+1)*M) r i := by
  let F := Y.gates S w
  let T := Y.passes Z hc hd (body hn hR z) h S
  let U := Y.screensAt S w ha z h
  let j := atSlot ha i
  have he : 0 ≤ M*h^q := by positivity
  have hf (l) : ‖CutOrder.front F T l‖ ≤ B :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      (F l).multiplier_bound).trans (ht l))
  have hg (l) : ‖back F T l‖ ≤ B :=
    (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (F (previous l)).multiplier_bound).trans (ht l))
  have hl : between ha i + 1 ≤ P.n+1 := (between_lt ha i).trans_le (slot_count S)
  obtain ⟨h₁,h₂⟩ := H
  constructor
  · intro p ξ hp hξ
    obtain ⟨y,hy,hu⟩ := h₁ p ξ hp hξ
    have hbf : ∀ A ∈ CutOrder.follow ha (CutOrder.front F T) i, ‖A‖ ≤ B := by
      intro A hA
      obtain ⟨l,_,rfl⟩ := follow_mem ha _ i hA
      exact hf l
    have hk : ‖adjoint (CutOrder.front F T (atSlot ha (i+1)))‖ ≤ B := by
      rw [adjoint.norm_map]
      exact hf _
    have he' := hy.terminal he hb (return_norm hbf) hk hu
      (n:=P.n+1) (by rw [return_length,follow_length]; exact hl)
    rw [return_prod] at he'
    rw [return_mul,mul_assoc ((B+1)^(P.n+1))]
    exact he'
  · intro p ξ hp hξ
    obtain ⟨y,hy,hu⟩ := h₂ p ξ hp hξ
    have hbg : ∀ A ∈ CutOrder.follow ha (back F T) i, ‖A‖ ≤ B := by
      intro A hA
      obtain ⟨l,_,rfl⟩ := follow_mem ha _ i hA
      exact hg l
    have hj : ‖Y.barriers S w (previous j) * T j * (U i).multiplier‖ ≤ B := by
      refine (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
        (U i).multiplier_bound).trans ?_)
      exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
        (Y.A.supportMask_norm _)).trans (ht j))
    rw [mul_assoc ((B+1)^(P.n+1))]
    exact hy.terminal he hb hbg hj hu (by rw [follow_length]; exact hl)

end Polygon.Transfer.NormalForm.Sectors.Mesh
