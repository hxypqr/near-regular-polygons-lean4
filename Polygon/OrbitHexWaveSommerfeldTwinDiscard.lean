import Polygon.OrbitHexWaveSommerfeldTwinRate
import Polygon.OrbitSpatialRadialControl

/-! Two successive true corners are discardable at some common positive
tolerance, uniformly in all subsequent meshes and observation bands. -/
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

open CornerPlan
variable {e : Fin (S.degree+1) → Fin N}

theorem discard_twins (h₅ : 5 ≤ N) (ht : P.t+P.t < 1/2)
    (hl : l ∈ sheets e (elapsed P S) X)
    (hc : (plan _ _ _ hl).Located R)
    (hi : i ∈ (plan _ _ _ hl).cuts) (hj : i+1 ∈ (plan _ _ _ hl).cuts) :
    ∃ a : ℝ, 0 < a ∧ Discardable P r S e X l a := by
  have hT (j : Fin (S.degree+1)) : elapsed P S j < 1/2 := by
    unfold elapsed TimeSlot.instant
    split <;> linarith [P.pos]
  have hg := CornerPlan.twin_gate h₅ hn hR hc.off hT
    (Finset.mem_compl.mp hi) (Finset.mem_compl.mp hj)
  obtain ⟨a,ha,hf⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    (hg.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨ε,δ,hδ,hb',hp,he⟩ := hf
  refine ⟨a,ha,?_⟩
  intro Y Z w h hw d hd hda hC hS C D H hband x q
  subst e
  have hN := hS.narrow hda S w X
  have hA : Y.Centered S w X a :=
    fun U hU => closedBall_subset_closedBall hda (hC U hU)
  have hh := he _ _ (hN i).1 (hN i).2 (hN (i+1)).1 (hN (i+1)).2
    _ (Y.fine.smooth.smooth (w i)) (Y.fine.smooth.support (w i))
  exact Mesh.mixed_twins_rate H hA hw ha (hband.mono hda) ht hl hi hj hp hb'
    hδ le_rfl hh x q

end Polygon.Transfer.NormalForm.Sectors

