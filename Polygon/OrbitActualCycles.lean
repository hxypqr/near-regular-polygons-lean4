import Polygon.OrbitActualClassical
import Polygon.OrbitGramStationary

/-! Actual propagation as a finite sum of physical cyclic phases.
The spatial and temporal tolerances depend only on the reference configuration. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh
open scoped Classical ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h ρ d : ℝ} {K : Body}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}
variable (F : Mobile Y Z)

open CornerPlan

theorem cyclic_expansion (h₅ : 5 ≤ N) (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (H : Surrounds D C) (hx : Y.Centered S w X d)
    (hp : Beam.MixedPrepared (beams (Y.A.edge ∘ w) (elapsed P S) X) J ρ d)
    (hw : Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) X) ρ (Y.slotApertures Z S))
    (V : Y.SeriesBundle Z S w J) (x : space N) (q : ℝ) {k : ℕ} (hk : q ≤ k) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      ∑ l ∈ Y.mixedLabels S w X J, F.cyclicValue S w X J V l C D x (truncationOrder S k) h s) := by
  have he (l : Fin (S.degree+1) → Beam.Image) (_ : l ∈ Y.mixedLabels S w X J) :
      Rate q (fun h s => F.signedValue C D S w X J l x h s -
        F.cyclicValue S w X J V l C D x (truncationOrder S k) h s) := by
    obtain ⟨M,_,hm⟩ := F.cyclic_estimate S w X J V l h₅ H x k
    refine Rate.lower ⟨M,?_⟩ hk
    filter_upwards [hm] with h hv s hs
    rw [Real.rpow_natCast]
    exact (hv s hs).2
  simpa only [Finset.sum_sub_distrib,sub_add_sub_cancel] using
    (F.signed_expansion b hc H hx hp hw x q).add (Rate.sum _ _ he)

theorem cyclic_mass (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (V : Y.SeriesBundle Z S w J) (l : Fin (S.degree+1) → Beam.Image)
    (C D : Cutoff) (x : space N) (k : ℕ) (h s : ℝ) :
    F.cyclicValue S w X J V l C D x k h s =
      physicalMass S.degree J.card (Y.slotPhase S w X J l (h • s • x))
        (F.symbol S w J V l C D (domain hn hR x h s) k (h • s • x) h) h := by
  unfold cyclicValue cyclicField physicalMass slotScale
  rw [inv_pow,mul_assoc,mul_left_comm]

theorem local_cycles (h₅ : 5 ≤ N) {r : ℝ} (hr : 0 < r)
    {e : Fin (S.degree+1) → Fin N} (hX : Reference P r S e X) :
    let J := directSet e (elapsed P S) X
    ∀ᶠ d in 𝓝[>] (0:ℝ),
    ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
    e = Y.A.edge ∘ w → Y.Centered S w X d → Y.ShortPair Z d →
    ∀ hs : ∀ i, i ∉ J → Y.Shielded Z S w i,
    ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff} (hc : Away C)
      (H : Surrounds D C) (x : space N) (q : ℝ) (k : ℕ), q ≤ k →
      Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
        ∑ l ∈ sheets e (elapsed P S) X,
          physicalMass S.degree J.card (Y.slotPhase S w X J l (h • s • x))
            (F.symbol S w J (seriesBundle hs) l C D (domain hn hR x h s)
              (truncationOrder S k) (h • s • x) h) h) := by
  intro J
  filter_upwards [(hX.mixed_control h₅ hr).filter_mono nhdsWithin_le_nhds]
    with d hd Y Z F w he hx hshort hs ι b C D hc H x q k hk
  subst e
  have h := F.cyclic_expansion h₅ b hc H hx hd.1 (hshort.narrow le_rfl S w X)
    (seriesBundle hs) x q hk
  simp_rw [cyclic_mass] at h
  exact h

end Polygon.Transfer.NormalForm.Sectors.Mobile
