import Polygon.OrbitHexWaveItineraries
import Polygon.OrbitHexWaveTraceError
import Polygon.OrbitHexWaveDensity

/-! Itineraries may match their local models up to errors of order h³
in operator norm before the final band cutoff. Nonstationary pieces
and such smoothing errors can be combined independently on each chart. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Transfer OrbitMark Physical Spectral

variable {j : Fin 12} {U : Routes j} {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C : Cutoff} {x : space 6} {b d : ℕ}

inductive Discrepancy (hn : 3 ≤ 6) (hR : Regular 6 R) (C : Cutoff) (x : space 6) :
    (ℝ → ℝ → ℂ) → Prop
  | off {f} (w : Discarded f) : Discrepancy hn hR C x f
  | clearance {X : Type} [MeasurableSpace X] {f} (w : Strict.Clearance X f) :
      Discrepancy hn hR C x f
  | operator {f} (w : Residual hn hR C x f) : Discrepancy hn hR C x f
  | zero {f} (h : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, f h s = 0) :
      Discrepancy hn hR C x f
  | add {f g} (u : Discrepancy hn hR C x f) (v : Discrepancy hn hR C x g) :
      Discrepancy hn hR C x (fun h s => f h s + g h s)

theorem Discrepancy.rate {f} (H : Discrepancy hn hR C x f) : Rate 1 f := by
  induction H with
  | off w => exact w.rate
  | clearance w => exact w.rate
  | operator w => exact w.rate
  | zero h =>
    refine ⟨0,?_⟩
    filter_upwards [h] with h hh s hs
    simp [hh s hs]
  | add _ _ u v => exact u.add v

namespace Itineraries
variable (T : Itineraries U b d) (hn : 3 ≤ 6) (hR : Regular 6 R)
    (C : Cutoff) (x : space 6)

structure LocalModels : Prop where
  critical : ∀ D : ↥U.pool, ∃ F,
    StrictWindow D.val C (baseLength (trials j)) x F ∧
      Discrepancy hn hR C x (fun h s =>
        T.block hn hR C x (.inl D) h s - average (baseLength (trials j)) (F h s))
  four : ∀ i, ∃ f, Strict.LocalKernels f ∧
    Discrepancy hn hR C x (fun h s => T.block hn hR C x (.inr (.inl i)) h s - f h s)
  off : ∀ i, Discrepancy hn hR C x (T.block hn hR C x (.inr (.inr i)))

variable {T hn hR C x}

theorem Classified.models (H : T.Classified hn hR C x) :
    T.LocalModels hn hR C x where
  critical D := by
    obtain ⟨F,hf,he⟩ := H.critical D
    refine ⟨F,hf,.zero ?_⟩
    filter_upwards [he] with h hh s hs
    exact sub_eq_zero.mpr (hh s hs)
  four i := ⟨_,H.four i,.zero (Eventually.of_forall fun _ _ _ => sub_self _)⟩
  off i := .off (H.off i)

theorem LocalModels.localization (H : T.LocalModels hn hR C x) :
    Nonempty (Localization hn hR U C x) := by
  classical
  choose F hf he using H.critical
  choose G hg hw using H.four
  let L := fun D : Circuit 6 3 => if hD : D ∈ U.pool then F ⟨D,hD⟩ else 0
  let Y := fun (D : ↥U.pool) h s =>
    T.block hn hR C x (.inl D) h s - average (baseLength (trials j)) (L D.val h s)
  let Z := fun i h s => T.block hn hR C x (.inr (.inl i)) h s - G i h s
  let V := fun i => T.block hn hR C x (.inr (.inr i))
  have hy (D : ↥U.pool) : Rate 1 (Y D) := by
    simpa only [Y,L,dif_pos D.property] using (he D).rate
  have herr := ((Rate.sum Finset.univ Y (fun D _ => hy D)).add
    (Rate.sum Finset.univ Z (fun i _ => (hw i).rate))).add
      (Rate.sum Finset.univ V (fun i _ => (H.off i).rate))
  refine ⟨⟨L,fun D hD => ?_,b,G,fun i => (hg i).angular,_,herr,?_⟩⟩
  · simpa only [L,dif_pos hD] using hf ⟨D,hD⟩
  · filter_upwards [self_mem_nhdsWithin] with h hh s _
    rw [T.split hn hR C x hh s,← U.pool.sum_attach (fun D =>
      average (baseLength (trials j)) (L D h s))]
    simp only [Y,Z,V,Finset.sum_sub_distrib]
    change _ = (∑ D : ↥U.pool, average (baseLength (trials j)) (L D.val h s)) + _ + _
    abel

end Itineraries

def PhysicalCharts (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j), Away C ∧
    ∀ x, ∃ b d, ∃ T : Itineraries U b d, T.LocalModels hn hR C x

theorem ClassifiedTraces.physical (H : ClassifiedTraces hn hR) : PhysicalCharts hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  refine ⟨C,U,hc,fun x => ?_⟩
  obtain ⟨b,d,T,hT⟩ := h x
  exact ⟨b,d,T,hT.models⟩

theorem PhysicalCharts.localizations (H : PhysicalCharts hn hR) : Localizations hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  refine ⟨C,U,hc,fun x => ?_⟩
  obtain ⟨_,_,_,hT⟩ := h x
  exact hT.localization

theorem PhysicalCharts.closed (H : PhysicalCharts hn hR) : Physical.Bounds hn hR :=
  H.localizations.closed

open OrbitFactor Wave

theorem PhysicalCharts.generation (H : PhysicalCharts hn hR) {ι : Type} [Fintype ι]
    (A : Invariants 6 ι) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {J : space 6 →L[ℝ] W} (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) :
    Generation (S.fullRow A) 6 :=
  Graded.generation A H.closed Z S

end Polygon.Hexagon.Packet
