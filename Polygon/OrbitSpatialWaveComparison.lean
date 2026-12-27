import Polygon.OrbitSpatialWaveInitial

/-! # Propagating a localized approximate wave through a captured time window -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology Transfer
open scoped InnerProductSpace
variable {K : Body} {T t : ℝ}

open NormalForm.Cone Window
variable {C : Cutoff} {W : Slab} {δ : ℝ}

theorem localized_duhamel (hc : Away C) (hd : 0 < δ) (ht : 0 ≤ T)
    (hw : W.Captures T) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, ∀ h : ℝ, 0 < h → ∀ r : ℝ, δ*√h ≤ r →
    ∀ (w : Mass K) (u v g : ℝ → Mass K), Forced K T u v g →
    ∀ ε : ℝ, (∀ s ∈ Icc (0:ℝ) T, ‖g s‖ ≤ ε) →
    ‖u T - smooth K W hc h T w‖ ≤
      T*ε*T + ‖u 0 - localCos K hc 0 h r w‖ + T*‖v 0 - localVelocity hc h r w‖ +
        M*h^k*‖w‖ := by
  obtain ⟨A,hA,ha⟩ := initial_gap hc hd k
  obtain ⟨B,hB,hb⟩ := velocity_gap hc hd k
  obtain ⟨D,hD,hf⟩ := rapid_smooth hw hc k
  refine ⟨A+T*B+D,by positivity,?_⟩
  intro K h hh r hr w u v g H ε he
  have h₁ := H.duhamel ht _ (velocity_exact hh C w (v 0)) he
  have h₂ := norm_sub_le_norm_sub_add_norm_sub (u 0) (localCos K hc 0 h r w) (band K C h w)
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (v 0) (localVelocity hc h r w) (velocity C h w)
  have h₅ := ha K h hh r hr w
  have h₆ := hb K h hh r hr w
  rw [norm_sub_rev] at h₅ h₆
  have h₄ : ‖U K T (band K C h w) - smooth K W hc h T w‖ ≤ D*h^k*‖w‖ :=
    ((U K T * band K C h - smooth K W hc h T).le_opNorm w).trans
      (mul_le_mul_of_nonneg_right (hf K h hh) (norm_nonneg _))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U K T (band K C h w)) _).trans ?_
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ ht,h₄,h₅,mul_le_mul_of_nonneg_left h₆ ht]

end Polygon.Hexagon.Packet.Spectral.Evolution
