import Polygon.OrbitEscapeGate
import Polygon.OrbitRouteStrictTolerance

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
variable {x : space N}

lemma splice_near {aa : Fin S.degree → Plane} {Q : Fin (S.degree+1) → ℝ} {h s : ℝ}
    {G : ℝ → ℝ → Pulse S} {v : Plane}
    (hc : Y.Centered S w X d) (hv : v ∈ Y.A.supports (w i))
    (ho : (aa,Q) ∈ F.Test C D x S w i G h s) :
    splice i aa v ∈ closedBall X d := by
  obtain ⟨hz,he⟩ := ho
  apply hc
  intro j
  by_cases hj : j = i
  · rwa [hj,splice_same]
  rw [splice_other hj]
  exact hz.support _ (((developed_support he).1 j hj).2)

set_option maxHeartbeats 700000 in
theorem site_rate (H : Surrounds D C) (hc : Y.Centered S w X d)
    (hw : w ∈ Y.surviving r Z S) (hd : 0 < d) (hb : InBand C D d)
    (he : ∀ g : Plane → ℂ, ContDiff ℝ ∞ g → Function.support g ⊆ Y.A.supports (w i) →
      Beam.SiteDecay hn hR (X (previous i)) (X (i+1)) d g
      (Y.siteKernel Z S w X J l i) (Y.siteKernel Z S w X J l (i+1)))
    (x : space N) (q : ℝ) :
    Rate q (F.signedValue C D S w X J l x) := by
  apply F.gate_rate (i:=i) H x q
  intro g hg hs k
  obtain ⟨U,hU⟩ := Y.realizes hw
  obtain ⟨B,hB,h⟩ := he g hg hs k
  have hv : ∀ᶠ z in 𝓝 (0:space N), z ∈ closedBall (0:space N) d := closedBall_mem_nhds _ hd
  refine ⟨B,hB,?_⟩
  filter_upwards [Cone.along_arc x (normal_data hn hR),Cone.along_arc x hv,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with t hg ht h₀ h₁ s hs ⟨aa,Q⟩ hp
  have hX := mem_closedBall.mp (F.splice_near hc (hU i) hp)
  obtain ⟨hz,ho⟩ := hp
  have hq (j : Fin (S.degree+1)) : Q j ∈ closedBall (1:ℝ) d :=
    mem_closedBall.mpr (hb _ _ ((developed_support ho).2 j)).le
  have hh (j : Fin (S.degree+1)) (hj : j ≠ i) : splice i aa 0 j ∈ closedBall (X j) d := by
    have hj' := (dist_le_pi_dist (splice i aa (U i)) X j).trans hX
    rw [splice_other hj] at hj'
    exact hj'
  have hn' := S.enough (by linarith [P.steps])
  have hl := previous_distinct hn' i
  have hr := step_distinct hn' i
  exact h t ⟨h₀,h₁.le⟩ _ (ht s hs) (hg s hs) _ (hh _ hl) ((developed_support ho).1 _ hl).1
    _ (hh _ hr) ((developed_support ho).1 _ hr).1 _ (hq i) _ (hq (i+1))


end Mobile
end Polygon.Transfer.NormalForm.Sectors
