import Polygon.OrbitHexWavePhysicalCharts
import Polygon.OrbitHexWaveCosineRoll
import Polygon.OrbitHexWaveConeSymbol

/-! Localized propagation hypotheses on cosine windows only.
Exact spectral inversion, all time-tail estimates, and spatial
reassembly are internal. The remaining comparison is local in time. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Transfer OrbitMark Physical Spectral
attribute [local instance] Spectral.pathFinite

variable {j : Fin 12} {U : Routes j} {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C D : Cutoff} {x : space 6} {b d : ℕ} {δ : ℝ} {H : Surrounds D C}

namespace Itineraries
variable (T : Itineraries U b d) (hn : 3 ≤ 6) (hR : Regular 6 R)
    (H : Surrounds D C) (x : space 6) (δ : ℝ)

open scoped Classical in
def localBlock (i : Class U b d) (h s : ℝ) :=
  ∑ p : Paths (T.stops h s) with T.classify h s p = i,
    localWord (moving hn hR x h s) C H.away h δ (T.stops h s) p

def total (h s : ℝ) :=
  ∑ i, T.localBlock hn hR H x δ i h s

theorem localSplit (h s : ℝ) :
    T.total hn hR H x δ h s =
      (∑ γ : ↥U.pool, T.localBlock hn hR H x δ (.inl γ) h s) +
        ((∑ i : Fin b, T.localBlock hn hR H x δ (.inr (.inl i)) h s) +
          ∑ i : Fin d, T.localBlock hn hR H x δ (.inr (.inr i)) h s) := by
  rw [total,Fintype.sum_sum_type,Fintype.sum_sum_type]

structure LocalComparisons : Prop where
  radius : 0 < δ
  finite : ∃ N, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, (T.stops h s).length ≤ N
  critical : ∀ γ : ↥U.pool, ∃ F,
    StrictWindow γ.val C (baseLength (trials j)) x F ∧
      Discrepancy hn hR C x (fun h s =>
        T.localBlock hn hR H x δ (.inl γ) h s - average (baseLength (trials j)) (F h s))
  four : ∀ i, ∃ f, Strict.LocalKernels f ∧
    Discrepancy hn hR C x (fun h s => T.localBlock hn hR H x δ (.inr (.inl i)) h s - f h s)
  off : ∀ i, Discrepancy hn hR C x (T.localBlock hn hR H x δ (.inr (.inr i)))

variable {T hn hR H x δ}

theorem LocalComparisons.error (P : T.LocalComparisons hn hR H x δ) :
    Residual hn hR C x (fun h s => raw hn hR C (baseLength (trials j)) h (s • x) -
      T.total hn hR H x δ h s) := by
  classical
  obtain ⟨N,hN⟩ := P.finite
  have he (h s : ℝ) : T.total hn hR H x δ h s = _ := Finset.sum_fiberwise
    Finset.univ (T.classify h s) (localWord (moving hn hR x h s) C H.away h δ (T.stops h s))
  simp_rw [he]
  exact H.remainder P.radius hn hR x _ _ T.duration N hN

theorem LocalComparisons.localization (P : T.LocalComparisons hn hR H x δ) :
    Nonempty (Localization hn hR U C x) := by
  classical
  choose F hf he using P.critical
  choose G hg hw using P.four
  let L := fun D : Circuit 6 3 => if hD : D ∈ U.pool then F ⟨D,hD⟩ else 0
  let Y := fun (D : ↥U.pool) h s =>
    T.localBlock hn hR H x δ (.inl D) h s - average (baseLength (trials j)) (L D.val h s)
  let Z := fun i h s => T.localBlock hn hR H x δ (.inr (.inl i)) h s - G i h s
  let V := fun i => T.localBlock hn hR H x δ (.inr (.inr i))
  have hy (D : ↥U.pool) : Rate 1 (Y D) := by
    simpa only [Y,L,dif_pos D.property] using (he D).rate
  have herr := ((Rate.sum Finset.univ Y (fun D _ => hy D)).add
    (Rate.sum Finset.univ Z (fun i _ => (hw i).rate))).add
      (Rate.sum Finset.univ V (fun i _ => (P.off i).rate))
  refine ⟨⟨L,fun D hD => ?_,b,G,fun i => (hg i).angular,_,P.error.rate.add herr,?_⟩⟩
  · simpa only [L,dif_pos hD] using hf ⟨D,hD⟩
  · filter_upwards [self_mem_nhdsWithin] with h _ s _
    rw [T.localSplit hn hR H x δ h s,← U.pool.sum_attach (fun D =>
      average (baseLength (trials j)) (L D h s))]
    simp only [Y,Z,V,Finset.sum_sub_distrib]
    change _ = (∑ D : ↥U.pool, average (baseLength (trials j)) (L D.val h s)) + _ + _
    abel

end Itineraries

def LocalCharts (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j), Away C ∧
    ∀ x, ∃ (D : Cutoff) (H : Surrounds D C) (δ : ℝ) (b d : ℕ)
      (T : Itineraries U b d), T.LocalComparisons hn hR H x δ

theorem LocalCharts.localizations (H : LocalCharts hn hR) : Localizations hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  refine ⟨C,U,hc,fun x => ?_⟩
  obtain ⟨_,_,_,_,_,_,hT⟩ := h x
  exact hT.localization

theorem LocalCharts.closed (H : LocalCharts hn hR) : Physical.Bounds hn hR :=
  H.localizations.closed

open OrbitFactor Wave

theorem LocalCharts.generation (H : LocalCharts hn hR) {ι : Type} [Fintype ι]
    (A : Invariants 6 ι) {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W]
    {J : space 6 →L[ℝ] W} (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) :
    Generation (S.fullRow A) 6 :=
  Graded.generation A H.closed Z S

end Polygon.Hexagon.Packet
