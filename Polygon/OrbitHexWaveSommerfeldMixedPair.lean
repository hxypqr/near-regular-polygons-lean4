import Polygon.OrbitSpatialSignedInner
import Polygon.OrbitHexWaveSommerfeldImageRate

/-! A mixed path requires two adjacent direct legs only.
The external factors need neither direct images nor smoothness. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open Cone.Slab.Slice Metric

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L r d : ℝ} {P : Subdivision hn hR L}
    {C D : Cutoff} {Y : Mesh P} {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {i : Fin (S.degree+1)} {G : ℝ → ℝ → Pulse S} {x : space N} {Z : Slab}
    {V : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}


lemma imagePair_congr {F F' : Pulse S} (hi : F i = F' i) (hj : F (i+1) = F' (i+1))
    (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ) :
    Y.imagePair S w i F X Q = Y.imagePair S w i F' X Q := by
  funext y
  rw [imagePair,imagePair,hi,hj]

theorem direct_pair_bound (hc : Y.Centered S w V d) (hw : w ∈ Y.surviving r Z S)
    (hd : 0 < d) (hb : InBand C D d)
    (hh : InteriorWall hn hR (developments (Y.A.edge ∘ w) l) V i d)
    (he : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ j, j = i ∨ j = i+1 →
      G h s j = Y.signedPath S w Z V l (h • s • x) h j) :
    Y.PairBound C D x S w i G := by
  intro m
  obtain ⟨U,hU⟩ := Y.realizes hw
  obtain ⟨M,hM,hp⟩ := hh.signed (elapsed P S) (Y.slotApertures Z S i)
    (Y.slotApertures Z S (i+1)) _ (Y.fine.smooth.smooth _) (hc.mask hw i) m
  have hu : ∀ᶠ z in 𝓝 (0:space N), z ∈ closedBall (0:space N) d := closedBall_mem_nhds _ hd
  refine ⟨M,hM,?_⟩
  filter_upwards [he,Cone.along_arc x hu,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h hg hv h₀ h₁ s hs X Q ho
  have ht := hc _ (developed_splice ho (hU i))
  have hq (j : Fin (S.degree+1)) : Q j ∈ closedBall (1:ℝ) d :=
    mem_closedBall.mpr (hb _ _ ((developed_support ho).2 j)).le
  rw [imagePair_congr (hg s hs i (.inl rfl)) (hg s hs (i+1) (.inr rfl)) X Q,
    Y.signedPair S w Z V l _ h i X Q (U i)]
  exact hp h ⟨h₀,h₁.le⟩ _ (hv s hs) _ ht _ (hq i) _ (hq (i+1)) _ _

end Polygon.Transfer.NormalForm.Sectors.Mesh

