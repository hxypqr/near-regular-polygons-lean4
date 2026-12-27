import Polygon.OrbitHexWavePatchPadded

/-! Uniform rapid norm estimates for the actual frequency localized
half-waves. No geometric regularity beyond local equality is needed. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Metric Set Tail Transfer

lemma padded_sub (K : Body) (A B : Operators (Mass K)) :
    padded K (A-B) = padded K A - padded K B := by
  ext1 x
  rfl

lemma FilterMask.multiplier_bound (m : FilterMask) : ‖m.multiplier‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one m.clip_le

lemma padded_right (K : Body) (A B : Operators (Mass K)) (m : FilterMask) :
    ‖padded K A * m.multiplier - padded K B * m.multiplier‖ ≤ ‖A-B‖ := by
  rw [← sub_mul,← padded_sub]
  exact (norm_mul_le (padded K (A-B)) m.multiplier).trans
    ((mul_le_of_le_one_right (norm_nonneg (padded K (A-B))) m.multiplier_bound).trans (padded_bound K _))

theorem rapid_agreement {C : Cutoff} (hc : Away C) {δ : ℝ} (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K Q : Body) (m : FilterMask) (c : Plane) (R r t h : ℝ),
      Agreement K Q c R → m.InBall c r → 0 < r → r+(|t|+δ) ≤ R → 0 < h →
        ‖padded K (U K t * band K C h) * m.multiplier -
          padded Q (U Q t * band Q C h) * m.multiplier‖ ≤ M * h^k := by
  obtain ⟨M,hM,he⟩ := rapid_local hc hd k
  refine ⟨M+M,add_nonneg hM hM,?_⟩
  intro K Q m c R r t h g hm hr ht hh
  let A (B : Body) := padded B (U B t * band B C h) * m.multiplier
  let D (B : Body) := padded B (localCos B hc t h δ) * m.multiplier
  have hv (B : Body) : ‖A B - D B‖ ≤ M*h^k := (padded_right B _ _ m).trans (he B t h hh)
  have heq : D K = D Q := g.padded_local hm hr hd ht hc h
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub (A K) (D K) (A Q)).trans ?_
  refine add_le_add (hv K) ?_
  rw [heq,norm_sub_rev]
  exact hv Q

end Polygon.Hexagon.Packet.Spectral
