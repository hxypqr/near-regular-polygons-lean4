import Polygon.OrbitHexWaveSommerfeldMixedPair
import Polygon.OrbitWordParamConeSlotMixedCost

/-! Rapid mixed-image decay with two neighboring reflections.
At the other sites the unexpanded kernels are allowed, with only a uniform angular gap. -/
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


lemma mixed_control (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (Z : Slab) (V : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (l : Fin (S.degree+1) → Beam.Image) (x : space N) :
    let G := fun h s : ℝ => Beam.mixed (beams (Y.A.edge ∘ w) (elapsed P S) V) J
      (Y.slotApertures Z S) (h • s • x) h (elapsed P S) l
    MeasurablePulses G ∧ BoundedPulses G := by
  intro F
  constructor
  · filter_upwards [Cone.along_arc x (normal_data hn hR)] with h hg s hs j
    exact Beam.mixed_meas _ _ _ (hg s hs) _ _ _ j
  intro j
  by_cases hj : j ∈ J
  · obtain ⟨M,hM,he⟩ := Beam.signed_cost (N:=N) (Y.slotApertures Z S j)
    refine ⟨M,hM,?_⟩
    filter_upwards with h s _ u v p
    simp only [F,Beam.mixed,if_pos hj]
    exact he _ _ _ _ _ _ _ _
  obtain ⟨a,ha,hg⟩ := Y.A.safe_near hn hR
  obtain ⟨M,hM,he⟩ := (Y.slotApertures Z S j).universal ha
  refine ⟨M,hM,?_⟩
  filter_upwards [Cone.along_arc x hg] with h hv s hs u v p
  simp only [F,Beam.mixed,if_neg hj,Beam.actual_eq]
  obtain ⟨hu,hu'⟩ := hv s hs (w j)
  exact he _ hu hu' _ _ _ _ _

theorem mixed_image_rate (H : Surrounds D C) (hc : Y.Centered S w V d)
    (hw : w ∈ Y.surviving r Z S) (hd : 0 < d) (hb : InBand C D d)
    (hh : InteriorWall hn hR (developments (Y.A.edge ∘ w) l) V i d)
    {J : Finset (Fin (S.degree+1))} (hi : i ∈ J) (hj : i+1 ∈ J)
    (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.imageIntegral C D (domain hn hR x h s) h S w
      (Beam.mixed (beams (Y.A.edge ∘ w) (elapsed P S) V) J
        (Y.slotApertures Z S) (h • s • x) h (elapsed P S) l)) := by
  obtain ⟨hm,hu⟩ := Y.mixed_control S w Z V J l x
  refine Y.image_pair_rate H hm hu (direct_pair_bound hc hw hd hb hh ?_) q
  filter_upwards with h s _ j he
  have ha : j ∈ J := he.elim (fun h => h.symm ▸ hi) (fun h => h.symm ▸ hj)
  funext u v p
  simp only [Beam.mixed,if_pos ha,signedPath]

end Polygon.Transfer.NormalForm.Sectors.Mesh

