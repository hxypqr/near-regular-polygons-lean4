import Polygon.CapacityReflected

/-! Energy of the vertical extension of the moving boundary trace.
In side coordinates the two components are p z + q z' and l z. The
three bounded coefficients include the derivatives of the cutoff and
the coordinate factors. -/
noncomputable section
namespace Polygon.Capacity.Side
open Metric Set Filter MeasureTheory

variable {z : ℝ → ℝ} {r A m e : ℝ}

/-- The coordinate expression for the energy of a localized extension.
The finite measure ρ carries the Jacobian on the inner domain. -/
def ExtensionEnergy (z : ℝ → ℝ) (r A e : ℝ) : Prop :=
  ∃ (ρ : Measure (ℝ × ℝ)) (p q l : ℝ × ℝ → ℝ), IsFiniteMeasure ρ ∧
    ρ.real univ ≤ A ∧
    (∀ᵐ x ∂ρ, x.1 ∈ ball edge r ∧ |p x| ≤ A ∧ |q x| ≤ A ∧ |l x| ≤ A) ∧
    e = ∫ x, ((p x * z x.1 + q x * deriv z x.1)^2 + (l x * z x.1)^2) ∂ρ

lemma component {u v : ℝ} (hu : |u| ≤ A) (hv : |v| ≤ m) :
    |u*v| ≤ A*m := by
  rw [abs_mul]
  exact mul_le_mul hu hv (abs_nonneg _) ((abs_nonneg _).trans hu)

lemma ExtensionEnergy.bound (h : ExtensionEnergy z r A e) (hc : Controlled z r m)
    (hm : 0 ≤ m) : e ≤ A * (5 * (A*m)^2) := by
  obtain ⟨ρ,p,q,l,hρ,hM,hb,he⟩ := h
  rw [he]
  refine le_trans (integral_mono_of_nonneg (Eventually.of_forall fun _ =>
    add_nonneg (sq_nonneg _) (sq_nonneg _)) (integrable_const (5 * (A*m)^2)) ?_) ?_
  · filter_upwards [hb] with x hx
    obtain ⟨hx,hp,hq,hl⟩ := hx
    have h₁ := component hp (hc.1 _ hx)
    have h₂ := component hq (hc.deriv_bound hm hx)
    have h₃ := component hl (hc.1 _ hx)
    have hu := pow_le_pow_left₀ (abs_nonneg _)
      ((abs_add_le _ _).trans (add_le_add h₁ h₂)) 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) h₃ 2
    rw [sq_abs] at hu hv
    change (p x * z x.1 + q x * deriv z x.1)^2 + (l x * z x.1)^2 ≤ _
    exact (add_le_add hu hv).trans_eq (by ring)
  rw [integral_const,smul_eq_mul]
  exact mul_le_mul_of_nonneg_right hM (by positivity)

lemma ExtensionEnergy.norm_bound {W : Type*} [NormedAddCommGroup W] {t : W}
    (h : ExtensionEnergy z r A (‖t‖^2)) (hc : Controlled z r m) (hA : 0 ≤ A)
    (hm : 0 ≤ m) : ‖t‖ ≤ Real.sqrt (5*A^3) * m := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact (h.bound hc hm).trans_eq (by ring)

end Polygon.Capacity.Side
