import Polygon.OrbitSpatialTelescope

/-! # Norm bounds for each of the five possible propagator blocks -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Transfer NormalForm.Cone
variable {σ : ℝ} {C D : Cutoff} {W Z : Slab} {t : ℝ}

def rawSteps (W : Slab) (hc : Away C) (hd : Away D) (t : ℝ)
    (i : TimeSlot) : OperatorFamily :=
  fun K h => i.wave (waveOp W hd t K h) (waveOp W hc t K h)

lemma rawSteps_single (W : Slab) (hc : Away C) (hd : Away D) (t : ℝ) :
    rawSteps W hc hd t (.ordinary .empty) = waveOp W hd t := by
  funext K h
  exact one_mul _

theorem raw_bound (W : Slab) (hc : Away C) (hd : Away D) (t : ℝ)
    (i : TimeSlot) : UniformBound (rawSteps W hc hd t i) := by
  have h₁ := waveOp_bound W hc t
  have h₂ := waveOp_bound W hd t
  cases i with
  | ordinary p =>
    cases p with
    | empty => rw [rawSteps_single]; exact h₂
    | wide => exact h₂.mul h₂
    | final => exact h₁.mul h₂
  | test u =>
    cases u
    · exact h₁
    · exact h₂.mul h₁

lemma TraceError.scalar {F G : OperatorFamily} (he : TraceError σ F G) (q : ℕ) :
    ∃ B : ℝ, ∀ K : Body, σ ≤ spectralSlope K → ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient),
      ‖spatialTrace b (F K h) - spatialTrace b (G K h)‖ ≤ B*h^q := by
  obtain ⟨M,_,hm⟩ := he q
  refine ⟨M*‖(1:Operators Ambient)‖*‖(1:Operators Ambient)‖,?_⟩
  intro K hK h hh ht ι b
  simpa only [one_mul,mul_one] using hm K hK h hh ht b 1 1

end Polygon.Hexagon.Packet.Spectral.Window
