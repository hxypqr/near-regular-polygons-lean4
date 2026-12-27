import Polygon.Bump

/-! # A spectral lower bound from an enclosing strip

Integrating by parts in the normal direction identifies the mass with
a weighted directional derivative. The elementary quadratic inequality
below then bounds the mass by the energy times the squared width.
-/

noncomputable section
namespace Polygon
namespace Trials
open MeasureTheory Real Set
open scoped ContDiff Topology

def height (x v y : Plane) := inner ℝ v (y-x)

lemma height_deriv (x v y : Plane) :
    HasFDerivAt (height x v) (innerSL ℝ v) y := by
  have h := (innerSL ℝ v).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)
  rw [ContinuousLinearMap.comp_id] at h
  exact h

lemma height_direction {v : Plane} (hv : ‖v‖ = 1) (x y : Plane) :
    fderiv ℝ (height x v) y v = 1 := by
  rw [(height_deriv x v y).fderiv,innerSL_apply_apply,real_inner_self_eq_norm_sq,hv,one_pow]

variable {u : Plane → ℝ} {x v : Plane} {r : ℝ} {K : Body}

lemma weighted_identity (hu : Smooth u) (x : Plane) (hv : ‖v‖ = 1) :
    Integrable (fun y => height x v y * fderiv ℝ (u*u) y v) ∧
    (∫ y, height x v y * fderiv ℝ (u*u) y v) = -mass u := by
  have hd : Differentiable ℝ (height x v) := fun y => (height_deriv x v y).differentiableAt
  have hu₂ : ContDiff ℝ ∞ (u*u) := hu.cd.mul hu.cd
  have hs : HasCompactSupport (u*u) := hu.cp.mul_left
  have hs' : HasCompactSupport (fun y => fderiv ℝ (u*u) y v) :=
    (hs.fderiv ℝ).comp_left (g:=fun L : Plane →L[ℝ] ℝ => L v) (by simp)
  have hi : Integrable (fun y => height x v y * fderiv ℝ (u*u) y v) := by
    have hc : Continuous (fun y => fderiv ℝ (u*u) y v) :=
      (hu₂.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hd.continuous.mul hc).integrable_of_hasCompactSupport
      (show HasCompactSupport (height x v * (fun y => fderiv ℝ (u*u) y v)) from hs'.mul_left)
  have h₁ : Integrable (fun y => fderiv ℝ (height x v) y v * (u*u) y) := by
    simpa only [height_direction hv,one_mul,Pi.mul_apply,pow_two] using hu.mass_int
  have h₂ : Integrable (fun y => height x v y * (u*u) y) :=
    (hd.continuous.mul hu₂.continuous).integrable_of_hasCompactSupport
      (show HasCompactSupport (height x v * (u*u)) from hs.mul_left)
  refine ⟨hi,?_⟩
  have h := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h₁ hi h₂
    (fun y _ => hd y) (fun y _ => hu₂.differentiable (by simp) y)
  simpa only [height_direction hv,one_mul,mass,pow_two,Pi.mul_apply] using h

lemma pointwise_strip (hu : Smooth u) (hs : tsupport u ⊆ interior K.pts)
    (hv : ‖v‖ = 1) (h : ∀ y ∈ K.pts, |inner ℝ v (y-x)| ≤ r) (y : Plane) :
    -(height x v y * fderiv ℝ (u*u) y v) ≤
      (1/2:ℝ) * (u y)^2 + (2*r^2) * ‖fderiv ℝ u y‖^2 := by
  have hd := hu.cd.differentiable (by simp) y
  have he : fderiv ℝ (u*u) y v = 2 * u y * fderiv ℝ u y v := by
    rw [fderiv_mul hd hd]
    simp
    ring
  rw [he]
  by_cases hy : y ∈ tsupport u
  · have hp : |height x v y| ≤ r := h y (interior_subset (hs hy))
    have hq : |fderiv ℝ u y v| ≤ ‖fderiv ℝ u y‖ := by
      simpa only [Real.norm_eq_abs,hv,mul_one] using (fderiv ℝ u y).le_opNorm v
    have hsq := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)) 2
    rw [mul_pow,sq_abs,sq_abs,mul_pow] at hsq
    nlinarith only [hsq,sq_nonneg (u y + 2*height x v y*fderiv ℝ u y v)]
  rw [(away hy).1]
  simp
  positivity

theorem mass_le_strip (hu : Smooth u) (hs : tsupport u ⊆ interior K.pts)
    (hv : ‖v‖ = 1) (h : ∀ y ∈ K.pts, |inner ℝ v (y-x)| ≤ r) :
    mass u ≤ 4*r^2 * energy u := by
  obtain ⟨hi,he⟩ := weighted_identity hu x hv
  have h₁ := hu.mass_int.const_mul (1/2:ℝ)
  have h₂ := hu.energy_int.const_mul (2*r^2)
  have hineq : (∫ y, -(height x v y * fderiv ℝ (u*u) y v)) ≤
      ∫ y, (1/2:ℝ) * (u y)^2 + 2*r^2 * ‖fderiv ℝ u y‖^2 :=
    integral_mono hi.neg (h₁.add h₂) (pointwise_strip hu hs hv h)
  rw [integral_neg,he,neg_neg,integral_add h₁ h₂,integral_const_mul,integral_const_mul] at hineq
  change mass u ≤ (1/2:ℝ) * mass u + 2*r^2 * energy u at hineq
  linarith

theorem strip_admissible (hv : ‖v‖ = 1) (h : ∀ y ∈ K.pts, |inner ℝ v (y-x)| ≤ r)
    {j : ℕ} {b : ℝ} (hb : admissible K j b) : 1 ≤ 4*r^2 * b := by
  obtain ⟨V,hfin,hd,hV⟩ := hb
  haveI : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hd]; omega)
  obtain ⟨u,hu⟩ := exists_ne (0:V)
  have hu' : (u : Plane → ℝ) ≠ 0 := fun h0 => hu (Subtype.ext h0)
  obtain ⟨y,hy⟩ := Function.ne_iff.mp hu'
  obtain ⟨hcd,hcp,hs,he⟩ := hV u u.property
  have hu₁ : Smooth u.val := ⟨hcd,hcp⟩
  have hm : 0 < mass u.val := integral_pos_of_integrable_nonneg_nonzero
    (hcd.continuous.pow 2) hu₁.mass_int (fun _ => sq_nonneg _) (x:=y) (pow_ne_zero _ hy)
  apply (mul_le_mul_iff_left₀ hm).mp
  rw [one_mul,mul_assoc]
  exact (mass_le_strip hu₁ hs hv h).trans (mul_le_mul_of_nonneg_left he (by positivity))

end Trials

/-- A strip of width 2r gives a lower bound on the first eigenvalue. -/
theorem strip (K : Body) (x v : Plane) (r : ℝ) (hr : 0 < r) (hv : ‖v‖ = 1)
    (h : ∀ y ∈ K.pts, |inner ℝ v (y-x)| ≤ r) :
    1 ≤ 4 * r^2 * eigen K 0 := by
  have hp : 0 < 4*r^2 := by positivity
  rw [← div_le_iff₀' hp]
  apply le_csInf (show {b | admissible K 0 b}.Nonempty from Trials.exists_admissible K 0)
  exact fun _ hb => (div_le_iff₀' hp).mpr (Trials.strip_admissible hv h hb)

end Polygon
