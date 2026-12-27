import Polygon.OrbitHexWaveSommerfeldPiJoint
import Polygon.OrbitHexWaveSommerfeldTemporalTube

/-! Exact temporal control on a physical sequence of charts. The
spatial variables are fixed in this step, including all sector tips. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Temporal
variable {C D : Cutoff} (hc : Away C) (hd : Away D) {n : ℕ} {a : ℝ}

lemma cut_cases (C D : Cutoff) (i : Fin (n+1)) :
    frequencyCut C D i = C ∨ frequencyCut C D i = D := by
  cases i using Fin.lastCases <;> simp [frequencyCut]

include hc hd in
lemma cut_away (i : Fin (n+1)) : Away (frequencyCut C D i) := by
  rcases cut_cases C D i with h|h
  · rwa [h]
  · rwa [h]

variable (W : Slab)

def localizedTime (δ : Fin (n+1) → ℝ) (x y : Fin (n+1) → Plane)
    (h t : ℝ) : ℂ :=
  ∫ U in tube (Fin (n+1)) h t, ∏ i,
    response W (cut_away hc hd i) (δ i) (x i) (y i) h t (U i)

theorem localizedTime_error (ha : 0 < a) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (δ : Fin (n+1) → ℝ),
      (∀ i, δ i ∈ Ioo 0 π ∧ a ≤ π-δ i) → ∀ (x y : Fin (n+1) → Plane) (h t : ℝ),
      0 < h → h ≤ 1 →
      ‖(∏ i, Region.waveKernel W (frequencyCut C D i) h t (δ i) id (x i) (y i)) -
        localizedTime hc hd W δ x y h t‖ ≤ M * h^q := by
  let j := q + 2*Fintype.card (Fin (n+1))
  obtain ⟨A,hA,ha'⟩ := envelope_bound W hc ha j
  obtain ⟨B,hB,hb'⟩ := envelope_bound W hd ha j
  refine ⟨(A+B)^Fintype.card (Fin (n+1)),by positivity,fun δ H x y h t hh hu => ?_⟩
  let F (i : Fin (n+1)) := response W (cut_away hc hd i) (δ i) (x i) (y i) h t
  have he (i : Fin (n+1)) :
      Region.waveKernel W (frequencyCut C D i) h t (δ i) id (x i) (y i) = ∫ u, F i u :=
    waveKernel_eq W (cut_away hc hd i) (H i).1 _ _ hh t
  simp_rw [he]
  refine integral_error hh q F (fun i => response_meas W (cut_away hc hd i) (H i).1
    measurable_const measurable_const measurable_id h t) (fun i => ?_)
  have hsel : ∀ (E : Cutoff) (hE : Away E), E = C ∨ E = D →
      let f := fun u => Temporal.weight j h t u * ‖response W hE (δ i) (x i) (y i) h t u‖
      Integrable f ∧ (∫ u, f u) ≤ (A+B)/h^2 := by
    intro E hE hEq
    rcases hEq with rfl|rfl
    · obtain ⟨hi,hb⟩ := ha' _ (H i).1 (H i).2 (x i) (y i) h t hh hu
      exact ⟨hi,hb.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB) (sq_nonneg _))⟩
    · obtain ⟨hi,hb⟩ := hb' _ (H i).1 (H i).2 (x i) (y i) h t hh hu
      exact ⟨hi,hb.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA) (sq_nonneg _))⟩
  exact hsel _ (cut_away hc hd i) (cut_cases _ _ _)

end Polygon.Transfer.NormalForm.Sectors
