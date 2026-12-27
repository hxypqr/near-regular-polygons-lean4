import Polygon.TwoModeAverageMeans

/-! # Selecting a smooth trial in one slab
Averaging over all positions incurs a Rayleigh cost given exactly by
the quotient of the one-dimensional cutoff. No normalization is required. -/

noncomputable section
namespace Polygon.Trials
open MeasureTheory Filter Set Slab
open scoped ContDiff

/-- A nonzero slice attains at most the averaged Rayleigh ratio.
The zero-mass slices require only nonnegative energy. -/
theorem Slab.good_shift {m e : ℝ → ℝ} {b : ℝ} (hm : Integrable m) (he : Integrable e)
    (hm₀ : ∀ a, 0 ≤ m a) (he₀ : ∀ a, 0 ≤ e a)
    (hm₁ : 0 < ∫ a, m a) (h : (∫ a, e a) ≤ b * ∫ a, m a) :
    ∃ a, 0 < m a ∧ e a ≤ b * m a := by
  by_contra! hbad
  let f : ℝ → ℝ := fun a => e a - b * m a
  have hi : Integrable f := he.sub (hm.const_mul b)
  have hp : 0 ≤ f := by
    intro a
    apply sub_nonneg.mpr
    rcases (hm₀ a).eq_or_lt with h₀|h₀
    · rw [← h₀,mul_zero]
      exact he₀ a
    exact (hbad a h₀).le
  have hz : (∫ a, f a) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hp)
    unfold f
    rw [integral_sub he (hm.const_mul b),integral_const_mul]
    exact sub_nonpos.mpr h
  have heq := (integral_eq_zero_iff_of_nonneg hp hi).mp hz
  apply hm₁.ne'
  apply (integral_eq_zero_iff_of_nonneg hm₀ hm).mpr
  filter_upwards [heq] with a ha
  rcases (hm₀ a).eq_or_lt with h₀|h₀
  · exact h₀.symm
  exact ((sub_pos.mpr (hbad a h₀)).ne' ha).elim

/-- For any compactly supported smooth cutoff in a slab of length l,
one translate of its product with u preserves nonzero mass and raises
the Rayleigh quotient by at most the cutoff's energy per unit mass. -/
theorem localize_slab (x v : Plane) (hv : ‖v‖ = 1) {l b : ℝ} {φ : ℝ → ℝ}
    (hs : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hi : tsupport φ ⊆ Ioo 0 l)
    (hm : 0 < ∫ r, (φ r)^2) (hb : (∫ r, (deriv φ r)^2) ≤ b * ∫ r, (φ r)^2)
    {u : Plane → ℝ} (hu : Smooth u) (hmu : 0 < mass u) :
    ∃ (a : ℝ) (w : Plane → ℝ), Smooth w ∧ tsupport w ⊆ tsupport u ∧
      (∀ p ∈ tsupport w, height x v p ∈ Ioo a (a+l)) ∧
      0 < mass w ∧ energy w ≤ (energy u / mass u + b) * mass w := by
  obtain ⟨hm',em⟩ := average_mass x v hs hc hu
  obtain ⟨he',ee⟩ := average_energy x v hv hs hc hu
  have hp : 0 < ∫ a, mass (localized x v φ u a) := em.symm ▸ mul_pos hmu hm
  have hl : (∫ a, energy (localized x v φ u a)) ≤
      (energy u / mass u + b) * ∫ a, mass (localized x v φ u a) := by
    rw [ee,em]
    refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hb hmu.le)).trans_eq ?_
    rw [add_mul,← mul_assoc (energy u / mass u),div_mul_cancel₀ _ hmu.ne']
    ring
  obtain ⟨a,ha,ha'⟩ := Slab.good_shift hm' he' (fun _ => mass_nonneg _)
    (fun _ => integral_nonneg fun _ => sq_nonneg _) hp hl
  exact ⟨a,localized x v φ u a,localized_smooth x v hs hu a,
    localized_support x v φ u a,localized_height x v hi u a,ha,ha'⟩

end Polygon.Trials
