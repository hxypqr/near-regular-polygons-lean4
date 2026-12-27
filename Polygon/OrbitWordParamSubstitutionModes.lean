import Polygon.OrbitWordParamSubstitution
import Polygon.OrbitWordParamModes

/-! # Stability on just the active spectral band -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Spectral

variable {n k r d : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n}
    {hR : Regular n R} {C : Cutoff} {x : space n} {B : CircuitFamily n r k}

namespace Schedule

variable (S : Schedule B d) (A : ShortTime hn hR x) (hc : Away C)

/-- Test the local propagator on single eigenvectors in the band.
The number of paths may be unbounded as h tends to zero. -/
def AccurateModes : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    ∀ j, C.band.weight (h * speed (domain hn hR x h s) j) ≠ 0 →
      (A h s).amplification (S.stops h s) * (A h s).modeTotal j (S.stops h s) ≤ M * h^(target r + 2)

theorem mode_residual (H : S.AccurateModes (C:=C) A) : Rate (target r) (S.defectTrace A hc) := by
  obtain ⟨M,hM,hA⟩ := H
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  let C' := adjusted B hc
  obtain ⟨b,hb⟩ := C'.band.compact.isCompact.bddAbove
  have hbound (t) (ht : C'.band.weight t ≠ 0) : t ≤ b := hb (subset_tsupport _ ht)
  refine ⟨b^2 * M * (chiBound C').choose / σ,?_⟩
  filter_upwards [hA,hK,self_mem_nhdsWithin] with h ha hs hh s hs'
  change 0 < h at hh
  rw [S.defectTrace_eq A hc hh]
  refine (bandTrace_mode hh hσ (hs s hs') hbound _ (M:=M * h^(target r+2))
    (by positivity) ?_).trans (le_of_eq ?_)
  · intro j hj
    have he : C.band.weight (h * speed (domain hn hR x h s) j) ≠ 0 := by
      intro h0
      let t := h * speed (domain hn hR x h s) j
      have hpos := C'.band.positive_freq t hj
      have hne : C'.chi 3 t ≠ 0 :=
        mul_ne_zero hj (Real.rpow_pos_of_pos hpos _).ne'
      apply hne
      rw [show C'.chi 3 t = C.chi r t from adjusted_chi B hc t,Cutoff.chi,
        show C.band.weight t = 0 from h0,zero_mul]
    exact ((A h s).mode_stability j (S.stops h s)).trans (ha s hs' j he)
  · rw [Real.rpow_add hh,Real.rpow_two]
    field_simp

/-- Either a full operator estimate or spectral-mode tests suffice. -/
theorem defect_rate (H : S.Accurate A ∨ S.AccurateModes (C:=C) A) :
    Rate (target r) (S.defectTrace A hc) := by
  rcases H with h|h
  · exact (S.residual A hc h).rate
  · exact S.mode_residual A hc h

end Schedule

end Polygon.Transfer.NormalForm
