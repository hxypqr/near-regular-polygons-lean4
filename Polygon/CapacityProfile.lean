import Polygon.CapacityRegularPart
import Polygon.CapacityPolarDerivative
import Polygon.CapacitySectors

/-! Uniform regularity on a family of sectors with fixed radius. -/
noncomputable section
namespace Polygon.Capacity.Expansion
open Real Bessel

variable (S : Expansion) {C R c r : ℝ}

def modulus (R C : ℝ) := (remConst C + radialConst C + angularConst C) / R

lemma constants (hC : 0 ≤ C) :
    0 ≤ remConst C ∧ 0 ≤ radialConst C ∧ 0 ≤ angularConst C := by
  have ht := total_nonneg
  have hb := bound_nonneg
  unfold remConst radialConst angularConst
  exact ⟨by positivity,by positivity,by positivity⟩

lemma modulus_nonneg (hR : 0 < R) (hC : 0 ≤ C) : 0 ≤ modulus R C := by
  obtain ⟨h₁,h₂,h₃⟩ := constants hC
  unfold modulus
  positivity

theorem value_estimate (hc : ∀ j, |S.coeff j| ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hs : r < R/2) (θ : ℝ) :
    |S.value R r θ - S.coeff 1| ≤ modulus R C * r := by
  have hC := (abs_nonneg _).trans (hc 1)
  obtain ⟨_,h₂,h₃⟩ := constants hC
  obtain ⟨hx,hx'⟩ := scaled hR hr hs
  refine (S.remainder_bound hc hx hx'.le _).trans ?_
  unfold modulus
  rw [← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hr.le) hR.le

theorem gradient_estimate (hc : ∀ j, |S.coeff j| ≤ C)
    (hR : 0 < R) (hr : 0 < r) (hs : r < R/2) (θ : ℝ) :
    ‖S.gradient R r θ‖ ≤ modulus R C := by
  have hC := (abs_nonneg _).trans (hc 1)
  obtain ⟨h₁,h₂,h₃⟩ := constants hC
  obtain ⟨hx,hx'⟩ := scaled hR hr hs
  let a := S.radialPart (r/R) (S.ν*θ)/R
  let b := S.transverse (r/R) (S.ν*θ)/R
  have h : ‖S.gradient R r θ‖ ≤ |a| + |b| := by
    have hn : ‖S.gradient R r θ‖^2 = a^2+b^2 := by
      rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
      rfl
    nlinarith [abs_nonneg a,abs_nonneg b,sq_abs a,sq_abs b,
      mul_nonneg (abs_nonneg a) (abs_nonneg b)]
  refine h.trans ?_
  unfold a b modulus
  rw [abs_div,abs_div,abs_of_pos hR,← add_div]
  exact div_le_div_of_nonneg_right
    ((add_le_add (S.radial_abs hc hx hx'.le _) (S.transverse_abs hc hx hx'.le _)).trans
      (by linarith)) hR.le

def corner (hR : 0 < R) (hc : ∀ j, |S.coeff j| ≤ C) (hf : c ≤ S.coeff 1) :
    Corner S.ν c (modulus R C) (R/2) where
  G := S.value R
  dG := S.gradient R
  first := S.coeff 1
  first_pos := hf
  remainder := fun _ hr θ _ => S.value_estimate hc hR hr.1 hr.2 θ
  derivative := fun _ hr θ _ => S.gradient_estimate hc hR hr.1 hr.2 θ

end Polygon.Capacity.Expansion
