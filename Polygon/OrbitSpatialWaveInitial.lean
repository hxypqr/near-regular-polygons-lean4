import Polygon.OrbitSpatialWaveVelocity
import Polygon.OrbitSpatialWaveShrinking

/-! # Local initial displacement and velocity from the same finite-speed window -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology Transfer
open scoped InnerProductSpace
variable {K : Body} {T t : ℝ}
open NormalForm.Cone Window
variable {C : Cutoff} {h r δ : ℝ}

def localVelocity (hc : Away C) (h r : ℝ) (v : Mass K) :=
  (-Complex.I / (h:ℂ)) • localCos K (momentum_away hc) 0 h r v

lemma initial_gap (hc : Away C) (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, ∀ h : ℝ, 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ∀ v : Mass K, ‖band K C h v - localCos K hc 0 h r v‖ ≤ M*h^k*‖v‖ := by
  obtain ⟨M,hm,he⟩ := shrinking_cosine hc hd k
  refine ⟨M,hm,fun K h hh r hr v => ?_⟩
  have h₁ := he K 0 h hh r hr
  rw [initial,one_mul] at h₁
  exact ((band K C h - localCos K hc 0 h r).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))

lemma velocity_gap (hc : Away C) (hd : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ K : Body, ∀ h : ℝ, 0 < h → ∀ r : ℝ, δ*√h ≤ r →
      ∀ v : Mass K, ‖velocity C h v - localVelocity hc h r v‖ ≤ M*h^k*‖v‖ := by
  obtain ⟨M,hm,he⟩ := initial_gap (momentum_away hc) hd (k+1)
  refine ⟨M,hm,fun K h hh r hr v => ?_⟩
  rw [velocity,localVelocity,←smul_sub,norm_smul,norm_div,norm_neg,Complex.norm_I,
    Complex.norm_real,Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left (he K h hh r hr v) (by positivity)).trans ?_
  rw [pow_succ]
  apply le_of_eq
  field_simp

end Polygon.Hexagon.Packet.Spectral.Evolution
