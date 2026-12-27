import Polygon.OrbitEscapeVary
import Polygon.OrbitActualCycles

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

variable {ρ : ℝ} {ι : Type}

/-- At a geometric tip continuation no angular smoothness is required
for a discarded branch. Only the two incident factors are tested. -/
theorem signed_filter (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (H : Surrounds D C) (hx : Y.Centered S w X d)
    (hp : Beam.MixedPrepared (beams (Y.A.edge ∘ w) (elapsed P S) X) J ρ d)
    (hw : Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) X) ρ (Y.slotApertures Z S))
    (x : space N) (q : ℝ)
    (keep : (Fin (S.degree+1) → Beam.Image) → Prop) [DecidablePred keep]
    (hkill : ∀ l ∈ Y.mixedLabels S w X J, ¬keep l → Rate q (F.signedValue C D S w X J l x)) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      ∑ l ∈ (Y.mixedLabels S w X J).filter keep, F.signedValue C D S w X J l x h s) := by
  let f := fun l => F.signedValue C D S w X J l x
  have he (l) (hl : l ∈ Y.mixedLabels S w X J) :
      Rate q (fun h s => f l h s - if keep l then f l h s else 0) := by
    by_cases h : keep l
    · exact ⟨0,Eventually.of_forall fun _ _ _ => by simp [h]⟩
    simpa only [if_neg h,sub_zero] using hkill l hl h
  simpa only [f,Finset.sum_filter,Finset.sum_sub_distrib,sub_add_sub_cancel] using
    (F.signed_expansion b hc H hx hp hw x q).add (Rate.sum _ _ he)

theorem cyclic_filter (h₅ : 5 ≤ N) (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (H : Surrounds D C) (hx : Y.Centered S w X d)
    (hp : Beam.MixedPrepared (beams (Y.A.edge ∘ w) (elapsed P S) X) J ρ d)
    (hw : Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) X) ρ (Y.slotApertures Z S))
    (V : Y.SeriesBundle Z S w J) (x : space N) (q : ℝ) {k : ℕ} (hk : q ≤ k)
    (keep : (Fin (S.degree+1) → Beam.Image) → Prop) [DecidablePred keep]
    (hkill : ∀ l ∈ Y.mixedLabels S w X J, ¬keep l → Rate q (F.signedValue C D S w X J l x)) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      ∑ l ∈ (Y.mixedLabels S w X J).filter keep, F.cyclicValue S w X J V l C D x (truncationOrder S k) h s) := by
  have he (l : Fin (S.degree+1) → Beam.Image) (_ : l ∈ (Y.mixedLabels S w X J).filter keep) :
      Rate q (fun h s => F.signedValue C D S w X J l x h s -
        F.cyclicValue S w X J V l C D x (truncationOrder S k) h s) := by
    obtain ⟨M,_,hm⟩ := F.cyclic_estimate S w X J V l h₅ H x k
    refine Rate.lower ⟨M,?_⟩ hk
    filter_upwards [hm] with h hv s hs
    rw [Real.rpow_natCast]
    exact (hv s hs).2
  simpa only [Finset.sum_sub_distrib,sub_add_sub_cancel] using
    (F.signed_filter b hc H hx hp hw x q keep hkill).add (Rate.sum _ _ he)

def atRest {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin N)
    (X : Fin (S.degree+1) → Plane) (l : Fin (S.degree+1) → Beam.Image) :=
  ∀ hl : l ∈ sheets e (elapsed P S) X, ¬(CornerPlan.plan _ _ _ hl).Varies R

variable {F} {e : Fin (S.degree+1) → Fin N}
theorem atRest_expansion (h₅ : 5 ≤ N) (ht : P.t + P.t < 1/2) (hr : 0 < r)
    (hx : Reference P r S e X) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
    e = Y.A.edge ∘ w → w ∈ Y.surviving r Z S → Y.Centered S w X d → Y.ShortPair Z d →
    (∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X, (CornerPlan.plan _ _ _ hl).Located R) →
    ∀ {C D : Cutoff} (hc : Away C) (H : Surrounds D C), Mesh.InBand C D d →
    ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) (x : space N) (q : ℝ),
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      ∑ l ∈ (sheets e (elapsed P S) X).filter (atRest (P:=P) S e X),
        F.signedValue C D S w X (directSet e (elapsed P S) X) l x h s) := by
  filter_upwards [varying_rate h₅ ht hr hx,(hx.mixed_control h₅ hr).filter_mono nhdsWithin_le_nhds]
    with d hu hm Y Z F w he hw hcen hs hl C D hc H hb ι b x q
  subst e
  apply F.signed_filter b hc H hcen hm.1 (hs.narrow le_rfl S w X) x q
    (atRest (P:=P) S (Y.A.edge ∘ w) X)
  intro l ha hk
  exact hu F w rfl hw hcen hs H hb l ha (hl _ ha)
    (Classical.byContradiction fun hv => hk (fun _ => hv)) x q

theorem no_rest_rate (h₅ : 5 ≤ N) (ht : P.t + P.t < 1/2) (hr : 0 < r)
    (hx : Reference P r S e X) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ {Y : Mesh P} {Z : Slab} (F : Mobile Y Z) (w : Y.SlotWord S),
    e = Y.A.edge ∘ w → w ∈ Y.surviving r Z S → Y.Centered S w X d → Y.ShortPair Z d →
    (∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X, (CornerPlan.plan _ _ _ hl).Located R) →
    (∀ l, ∀ hl : l ∈ sheets e (elapsed P S) X, (CornerPlan.plan _ _ _ hl).Varies R) →
    ∀ {C D : Cutoff} (hc : Away C) (H : Surrounds D C), Mesh.InBand C D d →
    ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) (x : space N) (q : ℝ),
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w)) := by
  filter_upwards [atRest_expansion h₅ ht hr hx]
    with d hu Y Z F w he hw hcen hs hl hv C D hc H hb ι b x q
  have hz : (sheets e (elapsed P S) X).filter (atRest (P:=P) S e X) = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro l hh
    obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hh
    exact hb ha (hv _ ha)
  simpa only [hz,Finset.sum_empty,sub_zero] using hu F w he hw hcen hs hl hc H hb b x q

end Mobile
end Polygon.Transfer.NormalForm.Sectors
