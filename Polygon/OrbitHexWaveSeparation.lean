import Polygon.OrbitHexWaveGrowth
import Polygon.OrbitHexWaveCut

/-! Exact finite propagation across smooth separating functions, first
for scalar components and then for the full complex mass space. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Energy
open Real Filter Topology MeasureTheory Capacity.Dirichlet Spectral

variable {K : Body} {φ : Plane → ℝ} {b : ℝ} {v : Mass K}

theorem part_vanish (hφ : Trials.Smooth φ) (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1)
    (hv : ∀ᵐ x ∂volume, b < φ x → v.val x = 0) (t : ℝ) (r : ℂ →L[ℝ] ℝ) :
    ∀ᵐ x ∂volume, b+|t| < φ x → part K r (propagate K t v) x = 0 := by
  have h₀ : ∀ᵐ x ∂volume, b < φ x → part K r v x = 0 := by
    filter_upwards [part_ae K r v,hv] with x hx hz hb
    rw [hx,hz hb,map_zero]
  have he (a : ℝ) (ha : 0 ≤ a) (B : Multiplier (weight φ a)) :
      mass B (part K r (propagate K t v)) ≤ Real.exp (a*(b+|t|)) * ‖part K r v‖^2 := by
    have hw (x : Plane) : 0 ≤ 1 + weight φ a x := by rw [weight_eq];positivity
    refine (propagation_bound K r B (weight_smooth hφ a) ha hw
      (weight_deriv hφ hd ha) v t).trans ?_
    rw [mul_add,add_comm,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mass_upper B ha h₀) (Real.exp_pos _).le
  have hs : ∀ᵐ x ∂volume, ∀ q : ℚ, b+|t| < q → (q:ℝ) < φ x →
      part K r (propagate K t v) x = 0 := by
    apply ae_all_iff.mpr
    intro q
    by_cases hq : b+|t| < (q:ℝ)
    · filter_upwards [cut hφ he hq] with x hx _ using hx
    · exact Eventually.of_forall fun _ h => (hq h).elim
  filter_upwards [hs] with x hx ht
  obtain ⟨q,hq,hu⟩ := exists_rat_btwn ht
  exact hx q hq hu

theorem separated (hφ : Trials.Smooth φ) (hd : ∀ x, ‖fderiv ℝ φ x‖ ≤ 1)
    (hv : ∀ᵐ x ∂volume, b < φ x → v.val x = 0) (t : ℝ) :
    ∀ᵐ x ∂volume, b+|t| < φ x → (propagate K t v).val x = 0 := by
  filter_upwards [part_vanish hφ hd hv t Complex.reCLM,part_vanish hφ hd hv t Complex.imCLM,
    part_ae K Complex.reCLM (propagate K t v),part_ae K Complex.imCLM (propagate K t v)]
    with x h₁ h₂ e₁ e₂ ht
  exact Complex.ext (e₁.symm.trans (h₁ ht)) (e₂.symm.trans (h₂ ht))

end Polygon.Hexagon.Packet.Energy
