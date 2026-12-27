import Polygon.OrbitHexWaveSommerfeldMixedFilter

/-! A local test at a single spatial site suffices for a mixed-word estimate.
Only neighboring physical endpoints in the interior are tested. -/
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

namespace Beam

abbrev SiteKernel (N : ℕ) [NeZero N] := space N → ℝ → Plane → Plane → ℝ → ℂ

def SiteDecay (hn : 3 ≤ N) (hR : Regular N R) (a b : Plane) (d : ℝ)
    (f : Plane → ℂ) (U V : SiteKernel N) : Prop :=
  ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ closedBall (0:space N) d,
    Tail.Fan.NormalData (body hn hR z) z →
    ∀ x ∈ closedBall a d, x ∈ interior (body hn hR z).pts →
    ∀ y ∈ closedBall b d, y ∈ interior (body hn hR z).pts →
    ∀ p ∈ closedBall (1:ℝ) d, ∀ q ∈ closedBall (1:ℝ) d,
      ‖∫ t in interior (body hn hR z).pts, f t * U z h x t p * V z h t y q‖ ≤ B*h^k

lemma SiteDecay.mono {a b : Plane} {f : Plane → ℂ} {U V : SiteKernel N}
    (H : SiteDecay hn hR a b d f U V) {δ : ℝ} (hδ : δ ≤ d) :
    SiteDecay hn hR a b δ f U V := by
  intro k
  obtain ⟨B,hB,h⟩ := H k
  exact ⟨B,hB,fun t ht z hz hg x hx hx' y hy hy' p hp q hq =>
    h t ht z (closedBall_subset_closedBall hδ hz) hg
      x (closedBall_subset_closedBall hδ hx) hx' y (closedBall_subset_closedBall hδ hy) hy'
      p (closedBall_subset_closedBall hδ hp) q (closedBall_subset_closedBall hδ hq)⟩

end Beam
namespace Mesh

def siteKernel (Y : Mesh P) (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (l : Fin (S.degree+1) → Beam.Image) (i : Fin (S.degree+1)) : Beam.SiteKernel N :=
  fun z h => Y.partialPath Z S (beams (Y.A.edge ∘ w) (elapsed P S) X) J z h l i

theorem mixed_site_rate (H : Surrounds D C) (hc : Y.Centered S w X d)
    (hw : w ∈ Y.surviving r Z S) (hd : 0 < d) (hb : InBand C D d)
    (he : Beam.SiteDecay hn hR (X (previous i)) (X (i+1)) d (Y.A.m (w i)).f
      (Y.siteKernel Z S w X J l i) (Y.siteKernel Z S w X J l (i+1)))
    (x : space N) (q : ℝ) :
    Rate q (Y.mixedValue Z C D x S w X J l) := by
  obtain ⟨hm,hu⟩ := Y.mixed_control S w Z X J l x
  refine Y.image_pair_rate H hm hu (i:=i) (x:=x) (w:=w) ?_ q
  intro k
  obtain ⟨U,hU⟩ := Y.realizes hw
  obtain ⟨B,hB,h⟩ := he k
  have hv : ∀ᶠ z in 𝓝 (0:space N), z ∈ closedBall (0:space N) d := closedBall_mem_nhds _ hd
  refine ⟨B,hB,?_⟩
  filter_upwards [Cone.along_arc x (normal_data hn hR),Cone.along_arc x hv,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with t hg ht h₀ h₁ s hs A Q ho
  have hX := mem_closedBall.mp (hc _ (developed_splice ho (hU i)))
  have hq (j : Fin (S.degree+1)) : Q j ∈ closedBall (1:ℝ) d :=
    mem_closedBall.mpr (hb _ _ ((developed_support ho).2 j)).le
  have hh (j : Fin (S.degree+1)) (hj : j ≠ i) : splice i A 0 j ∈ closedBall (X j) d := by
    have hj' := (dist_le_pi_dist (splice i A (U i)) X j).trans hX
    rw [splice_other hj] at hj'
    exact hj'
  have hn' := S.enough (by linarith [P.steps])
  have hl := previous_distinct hn' i
  have hr := step_distinct hn' i
  exact h t ⟨h₀,h₁.le⟩ _ (ht s hs) (hg s hs) _ (hh _ hl) ((developed_support ho).1 _ hl).1
    _ (hh _ hr) ((developed_support ho).1 _ hr).1 _ (hq i) _ (hq (i+1))

end Mesh
end Polygon.Transfer.NormalForm.Sectors

