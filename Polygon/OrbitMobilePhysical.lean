import Polygon.OrbitMobileSymbols
import Polygon.OrbitMobileMass
import Polygon.OrbitRouteMovingAperture
import Polygon.OrbitSpatialThinBand

/-! # Simultaneous physical sampling for actual hexagons

There are no wave comparison inputs to this construction. It places all
48 trajectories of each trial on the same mesh as the observed trace. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Window
open scoped Classical
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body}
    {hn : 3 ≤ n} {hR : Regular n R} {B : CircuitFamily n m k}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff} {ι : Type}
    {ℓ : ℝ} {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

theorem Mesh.ClearMesh.shrink {α : ℝ} (h : Y.ClearMesh α) (hℓ : ℓ ≤ α) :
    Y.ClearMesh ℓ := by
  intro w hw X hx i
  exact (h w hw X hx i).imp (fun h j => hℓ.trans_lt (h j)) (fun h j => hℓ.trans_lt (h j))

namespace Mobile

theorem measured_difference (B : CircuitFamily n m k)
    {P : Subdivision hn hR B.L} {Y : Mesh P} (F : Mobile Y Z)
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    (H : ∀ E, Isolated E → Synced E (T E))
    (A : Origins B Y ℓ) (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (hd : Surrounds D (adjusted B hc)) (x : space n)
    (he : Rate ((m:ℝ)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
          F.trimmed b ℓ T (adjusted_away B hc) hd.away x m h s)) :
    Rate ((m:ℝ)/2-3/4) (fun h s =>
      (B.unscaled C hn hR h (s • x) - h^((m:ℝ)/2-1) • B.geometric C h (s • x)) -
      (F.trimmed b ℓ T (adjusted_away B hc) hd.away x m h s -
        h^((m:ℝ)/2-1) • (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
          ∑ w : Y.SlotWord (T E), amount B F H A C x E w s))) := by
  obtain ⟨c,hc'⟩ := he.add (B.frozen_error C hn x)
  refine ⟨c,?_⟩
  filter_upwards [hc'] with h hh s hs
  rw [amount_sum B F H A C x]
  refine le_trans (le_of_eq ?_) (hh s hs)
  congr 1
  abel

end Mobile

section
variable {h₆ : 3 ≤ 6} {hK : Regular 6 R} {j : Fin 12}
    {P : Subdivision h₆ hK (baseLength (trials j))} {Y : Mesh P}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

def HexSamples.origins (A : HexSamples P ℓ T) (Y : Mesh P) (hP : P.t < 1) :
    Mobile.Origins (Hexagon.Physical.family (trials_pos j)) Y ℓ where
  X i := HexCurve.sample P (A.route i)
  hX i := (HexCurve.sampled P (A.physical i).chain hP).1.continuousOn
  hx i := (ae_restrict_mem measurableSet_Icc).mono fun t ht =>
    ⟨(HexCurve.sampled P (A.physical i).chain hP).2.1 t ht,A.clear i t ht⟩

theorem HexSamples.no_origin (A : HexSamples P ℓ T) (hP : P.t < 1) (F : Mobile Y Z)
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (T E)} (hw : ∀ i, ¬ A.Passage Y E w i)
    (C : Cutoff) (x : space 6) (s : ℝ) :
    Mobile.amount (Hexagon.Physical.family (trials_pos j)) F A.ordered
      (A.origins Y hP) C x E w s = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  exact (congrArg (· • _) (A.mobileMass_zero_of_no_passage F (hw i))).trans (zero_smul ..)

theorem hexagon_registered_trace (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12)
    {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let B := Hexagon.Physical.family (trials_pos j)
    ∃ (P : Subdivision hn hR (baseLength (trials j))) (_ : P.t + P.t < δ)
      (ht : P.t < 1) (ℓ : ℝ) (_ : 0 < ℓ)
      (Y : Mesh P) (Z : Slab) (F : Mobile Y Z) (_ : 4 * Y.ε ≤ ℓ)
      (_ : Y.ClearMesh ℓ) (_ : Y.ShortPair Z ε) (_ : Z.Supported)
      (_ : Confined Y.A P.radius (P.t+P.t) Z)
      (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)) (A : HexSamples P ℓ T)
      (C D : Cutoff) (hc : Away C) (hd : Surrounds D (adjusted B hc)),
      (∀ a : TimeSlot, ∀ u : ℝ, (a.bandpass (adjusted B hc) D).band.weight u ≠ 0 →
        dist u 1 < ε) ∧
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) (x : space 6),
      Rate ((3:ℝ)/2-3/4) (fun h s =>
        (B.unscaled C hn hR h (s • x) - h^((3:ℝ)/2-1) • B.geometric C h (s • x)) -
        (F.trimmed b ℓ T (adjusted_away B hc) hd.away x 3 h s -
          h^((3:ℝ)/2-1) • (∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
            ∑ w : Y.SlotWord (T E), Mobile.amount B F A.ordered (A.origins Y ht) C x E w s))) := by
  intro B
  have h₅ : 5 ≤ 6 := by decide
  have hL : 0 < baseLength (trials j) := B.pos
  obtain ⟨P,hp,r,hr,hy⟩ := mobile_double_meshes h₅ hn hR hL (lt_min hδ zero_lt_one)
  have ht : P.t < 1 := by linarith [(lt_min_iff.mp hp).2,P.pos]
  obtain ⟨g,hg⟩ := HexCurve.family_curves hR j
  have hclear := eventually_all.mpr fun i => (HexCurve.sampled P (hg i).chain ht).2.2
  obtain ⟨ℓ,hℓ,hℓr,hg'⟩ := ((show ∀ᶠ u in 𝓝[>] (0:ℝ), 0 < u from self_mem_nhdsWithin).and
    (((eventually_lt_nhds hr).and hclear).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨Y,Z,_,hs,hc,hz,hconf,⟨F⟩⟩ := hy _ (lt_min hε (show 0 < ℓ/4 by positivity))
  have hu : Y.ClearMesh ℓ := hc.shrink hℓr.le
  obtain ⟨T,hT,hobs⟩ := F.observed_trimmed B h₅ hu
  let A : HexSamples P ℓ T := ⟨g,hg,hg',fun E h => (hT E h).some⟩
  obtain ⟨C,D,hC,hD,hband⟩ := thin_band B hε
  obtain ⟨hy',h₁,h₂,h₃,h₄⟩ := hs
  have hl := min_le_left ε (ℓ/4)
  have hl' := min_le_right ε (ℓ/4)
  refine ⟨P,(lt_min_iff.mp hp).1,ht,ℓ,hℓ,Y,Z,F,by linarith,hu,
    ⟨hy'.trans_le hl,by linarith,by linarith,by linarith,by linarith⟩,hz,hconf,T,A,
    C,D,hC,hD,hband,fun {_} b x => ?_⟩
  exact Mobile.measured_difference B F A.ordered (A.origins Y ht) b hC hD x (hobs b hC hD x)
end
end Polygon.Transfer.NormalForm.Sectors
