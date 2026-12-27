import Polygon.OrbitWordParamConeRadialOrientation
import Polygon.OrbitSpatialRadialControl

/-! # Elimination of a true corner adjacent to a nonstationary signed image -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

variable {j : Fin N} {ε δ : ℝ}


open CornerPlan
variable {e : Fin (S.degree+1) → Fin N}

theorem discard_before (h₅ : 5 ≤ N) (ht : P.t+P.t < 1/2)
    (hl : l ∈ sheets e (elapsed P S) X) (h : (plan _ _ _ hl).Located R)
    (hi : i ∈ (plan _ _ _ hl).cuts) (hj : i+1 ∉ (plan _ _ _ hl).cuts)
    (hv : 0 < (plan _ _ _ hl).radialSlope i (tip (e i+1))) :
    ∃ a : ℝ, 0 < a ∧ Discardable P r S e X l a := by
  let A := beams e (elapsed P S) X i
  let B := beams e (elapsed P S) X (i+1)
  have hu := (plan _ _ _ hl).corner i hi
  have hi' : i ∉ directSet e (elapsed P S) X := Finset.mem_compl.mp hi
  have hj' : i+1 ∈ directSet e (elapsed P S) X :=
    not_not.mp (Finset.mem_compl.not.mp hj)
  have hT : elapsed P S i < 1/2 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have hdist : dist (X i) (tip (e i+1)) < 1/2 :=
    (le_add_of_nonneg_left dist_nonneg).trans_lt (hu.trans_lt hT)
  have hb := h.ne_after i
  rw [after,if_neg hj] at hb
  rw [radialSlope,before,after,if_pos hi,if_neg hj] at hv
  obtain ⟨a,ha,hpass⟩ := Beam.corner_before (A:=A) (B:=B) (u:=l (i+1))
    h₅ hn hR (h.off _ _) (h.off _ _) hb hu hv
  obtain ⟨ε,δ,_,hε,hδ,hδ',_,hp⟩ :=
    radial_local h₅ hn hR (dist_pos.mpr (h.off i _)) hdist ha
  refine ⟨δ,hδ,?_⟩
  intro Y Z w he hw d hd hd' hc hs C D H hh x q
  subst e
  have hn' := hs.narrow le_rfl S w X
  have hh' := hpass d ε δ (hd'.trans (hδ'.trans hε)) hε hδ (hδ'.trans hε)
    (Y.slotApertures Z S i) (Y.slotApertures Z S (i+1))
    (hn' i).1 (hn' i).2 (Y.A.m (w i)).f (Y.fine.smooth.smooth (w i))
    (Y.fine.smooth.support (w i))
  refine Mesh.mixed_tick_rate (i:=i) H hc hw hd hh hp hd' hδ le_rfl ?_ x q
  rw [Mesh.siteKernel_actual hi',Mesh.siteKernel_signed hj']
  exact hh'

theorem discard_after (h₅ : 5 ≤ N) (ht : P.t+P.t < 1/2)
    (hl : l ∈ sheets e (elapsed P S) X) (h : (plan _ _ _ hl).Located R)
    (hi : i ∉ (plan _ _ _ hl).cuts) (hj : i+1 ∈ (plan _ _ _ hl).cuts)
    (hv : 0 < (plan _ _ _ hl).radialSlope i (tip (e (i+1)+1))) :
    ∃ a : ℝ, 0 < a ∧ Discardable P r S e X l a := by
  let A := beams e (elapsed P S) X i
  let B := beams e (elapsed P S) X (i+1)
  have hu := (plan _ _ _ hl).corner (i+1) hj
  rw [previous_next] at hu
  have hj' : i+1 ∉ directSet e (elapsed P S) X := Finset.mem_compl.mp hj
  have hi' : i ∈ directSet e (elapsed P S) X :=
    not_not.mp (Finset.mem_compl.not.mp hi)
  have hT : elapsed P S (i+1) < 1/2 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have hdist : dist (X i) (tip (e (i+1)+1)) < 1/2 :=
    (le_add_of_nonneg_right dist_nonneg).trans_lt (hu.trans_lt hT)
  have hb := h.ne_before i
  rw [before,if_neg hi,developments,List.reverse_reverse] at hb
  rw [radialSlope,before,after,if_neg hi,if_pos hj,developments,List.reverse_reverse] at hv
  obtain ⟨a,ha,hpass⟩ := Beam.corner_after (A:=A) (B:=B) (u:=l i)
    h₅ hn hR (h.off _ _) (h.off _ _) hb hu hv
  obtain ⟨ε,δ,_,hε,hδ,hδ',_,hp⟩ :=
    radial_local h₅ hn hR (dist_pos.mpr (h.off i _)) hdist ha
  refine ⟨δ,hδ,?_⟩
  intro Y Z w he hw d hd hd' hc hs C D H hh x q
  subst e
  have hn' := hs.narrow le_rfl S w X
  have hh' := hpass d ε δ (hd'.trans (hδ'.trans hε)) hε hδ (hδ'.trans hε)
    (Y.slotApertures Z S i) (Y.slotApertures Z S (i+1))
    (hn' (i+1)).1 (hn' (i+1)).2 (Y.A.m (w i)).f (Y.fine.smooth.smooth (w i))
    (Y.fine.smooth.support (w i))
  refine Mesh.mixed_tick_rate (i:=i) H hc hw hd hh hp hd' hδ le_rfl ?_ x q
  rw [Mesh.siteKernel_signed hi',Mesh.siteKernel_actual hj']
  exact hh'
end Polygon.Transfer.NormalForm.Sectors
