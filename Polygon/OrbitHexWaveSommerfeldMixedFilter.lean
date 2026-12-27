import Polygon.OrbitHexWaveSommerfeldMixedRate
import Polygon.OrbitWordParamConeSlotPartial
import Polygon.OrbitSpatialSignedRate

/-! Partial image expansion with an arbitrary retention criterion.
Every discarded branch may use its own interior site. -/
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

variable {J : Finset (Fin (S.degree+1))} {ρ : ℝ}

abbrev mixedLabels (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (V : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1))) :=
  Fintype.piFinset (Beam.labels (beams (Y.A.edge ∘ w) (elapsed P S) V) J)

def mixedValue (Y : Mesh P) (Z : Slab) (C D : Cutoff) (x : space N)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (V : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (l : Fin (S.degree+1) → Beam.Image) (h s : ℝ) :=
  Y.imageIntegral C D (domain hn hR x h s) h S w
    (Y.partialPath Z S (beams (Y.A.edge ∘ w) (elapsed P S) V) J (h • s • x) h l)

theorem mixed_expansion (H : Surrounds D C) (hc : Y.Centered S w V d)
    (hp : Beam.MixedPrepared (beams (Y.A.edge ∘ w) (elapsed P S) V) J ρ d)
    (hu : Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) V) ρ (Y.slotApertures Z S))
    (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.slotIntegral Z C D x h s S w -
      ∑ l ∈ Y.mixedLabels S w V J, Y.mixedValue Z C D x S w V J l h s) := by
  obtain ⟨k,hk⟩ := exists_nat_gt q
  apply Rate.lower _ hk.le
  obtain ⟨M,_,hm⟩ := Y.slot_mixed Z S w _ J H (fun _ => rfl) hp hu hc.covers x k
  refine ⟨M,?_⟩
  filter_upwards [hm] with h hh s hs
  rw [Real.rpow_natCast]
  exact hh s hs

theorem mixed_filter (H : Surrounds D C) (hc : Y.Centered S w V d)
    (hp : Beam.MixedPrepared (beams (Y.A.edge ∘ w) (elapsed P S) V) J ρ d)
    (hu : Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) V) ρ (Y.slotApertures Z S))
    (keep : (Fin (S.degree+1) → Beam.Image) → Prop) [DecidablePred keep]
    (x : space N) (q : ℝ)
    (he : ∀ l ∈ Y.mixedLabels S w V J, ¬keep l → Rate q (Y.mixedValue Z C D x S w V J l)) :
    Rate q (fun h s => Y.slotIntegral Z C D x h s S w -
      ∑ l ∈ (Y.mixedLabels S w V J).filter keep, Y.mixedValue Z C D x S w V J l h s) := by
  let f := Y.mixedValue Z C D x S w V J
  have he' (l) (hl : l ∈ Y.mixedLabels S w V J) :
      Rate q (fun h s => f l h s - if keep l then f l h s else 0) := by
    by_cases h : keep l
    · exact ⟨0,Eventually.of_forall fun _ _ _ => by simp [h]⟩
    simpa only [if_neg h,sub_zero] using he l hl h
  simpa only [f,Finset.sum_filter,Finset.sum_sub_distrib,sub_add_sub_cancel] using
    (mixed_expansion H hc hp hu x q).add (Rate.sum _ _ he')

theorem mixed_direct_filter (H : Surrounds D C) (hc : Y.Centered S w V d)
    (hw : w ∈ Y.surviving r Z S) (hd : 0 < d) (hb : InBand C D d)
    (hp : Beam.MixedPrepared (beams (Y.A.edge ∘ w) (elapsed P S) V) J ρ d)
    (hu : Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) V) ρ (Y.slotApertures Z S))
    (keep : (Fin (S.degree+1) → Beam.Image) → Prop) [DecidablePred keep]
    (he : ∀ l ∈ Y.mixedLabels S w V J, ¬keep l → ∃ i ∈ J, i+1 ∈ J ∧
      InteriorWall hn hR (developments (Y.A.edge ∘ w) l) V i d)
    (x : space N) (q : ℝ) :
    Rate q (fun h s => Y.slotIntegral Z C D x h s S w -
      ∑ l ∈ (Y.mixedLabels S w V J).filter keep, Y.mixedValue Z C D x S w V J l h s) := by
  apply mixed_filter H hc hp hu keep x q
  intro l hl hk
  obtain ⟨i,hi,hj,hh⟩ := he l hl hk
  exact mixed_image_rate H hc hw hd hb hh hi hj x q

end Polygon.Transfer.NormalForm.Sectors.Mesh

