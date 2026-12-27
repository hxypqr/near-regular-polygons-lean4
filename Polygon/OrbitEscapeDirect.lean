import Polygon.OrbitEscapeSite
import Polygon.OrbitSpatialMixedSum

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric
open scoped ContDiff Classical

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {Z : Slab}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}

namespace Mobile
open Mesh CornerPlan
variable (F : Mobile Y Z)

set_option maxHeartbeats 800000 in
theorem direct_rate (H : Surrounds D C) (hc : Y.Centered S w X d)
    (hw : w ∈ Y.surviving r Z S) (hd : 0 < d) (hb : InBand C D d)
    (hh : InteriorWall hn hR (developments (Y.A.edge ∘ w) l) X i d)
    (hi : i ∈ J) (hj : i+1 ∈ J)
    (x : space N) (q : ℝ) :
    Rate q (F.signedValue C D S w X J l x) := by
  apply F.gate_rate (i:=i) H x q
  intro g hg hs k
  obtain ⟨U,hU⟩ := Y.realizes hw
  obtain ⟨M,hM,hp⟩ := hh.signed (elapsed P S) (Y.slotApertures Z S i)
    (Y.slotApertures Z S (i+1)) g hg (hs.trans (hc.full_support hw i)) k
  have hv : ∀ᶠ z in 𝓝 (0:space N), z ∈ closedBall (0:space N) d := closedBall_mem_nhds _ hd
  refine ⟨M,hM,?_⟩
  filter_upwards [along_arc x hv,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with t ht h₀ h₁ s hs ⟨aa,Q⟩ he
  have hX := F.splice_near hc (hU i) he
  obtain ⟨hz,ho⟩ := he
  have hq (j : Fin (S.degree+1)) : Q j ∈ closedBall (1:ℝ) d :=
    mem_closedBall.mpr (hb _ _ ((developed_support ho).2 j)).le
  have hn' := S.enough (by linarith [P.steps])
  have hu := hp t ⟨h₀,h₁.le⟩ _ (ht s hs) _ hX _ (hq i) _ (hq (i+1))
    (elapsed P S i) (elapsed P S (i+1))
  simp only [doublePulse,splice_other (previous_distinct hn' i),splice_other (step_distinct hn' i)] at hu
  simp only [left,right,pulses,partialPath,Beam.mixed,if_pos hi,if_pos hj]
  exact hu

end Mobile
end Polygon.Transfer.NormalForm.Sectors
