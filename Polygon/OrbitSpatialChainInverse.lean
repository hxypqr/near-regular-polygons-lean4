import Polygon.OrbitSpatialChainStationary
import Polygon.OrbitWordParamFamily

/-! # Local integration in the positive transverse normal coordinates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain.Positive
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
variable {m : ℕ}

open Set
open scoped ContDiff

structure Inverse (f g : V m → V m) : Prop where
  zero : g 0 = 0
  smooth : ContDiffAt ℝ ω g 0
  left : ∀ᶠ x in 𝓝 0, g (f x) = x
  right : ∀ᶠ y in 𝓝 0, f (g y) = y
  jacobian : (fderiv ℝ g 0).det = (fderiv ℝ f 0).det⁻¹

variable {f g : V m → V m}

theorem inverse_exists (hf : ContDiffAt ℝ ω f 0) (h0 : f 0 = 0)
    (hd : (fderiv ℝ f 0).det ≠ 0) : ∃ g, Inverse f g := by
  let L := fderiv ℝ f 0
  have hu : IsUnit (LinearMap.det L.toLinearMap) := isUnit_iff_ne_zero.mpr hd
  let e : V m ≃L[ℝ] V m := (LinearMap.equivOfIsUnitDet hu).toContinuousLinearEquiv
  have he : HasFDerivAt f (e : V m →L[ℝ] V m) 0 := by
    have he' : (e : V m →L[ℝ] V m) = L := ContinuousLinearMap.ext
      (fun x => LinearMap.equivOfIsUnitDet_apply hu x)
    rw [he']
    exact (hf.differentiableAt (by simp)).hasFDerivAt
  have hn : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hs := hf.hasStrictFDerivAt' he hn
  let g := hf.localInverse he hn
  refine ⟨g,?_,?_,hs.eventually_left_inverse,?_,?_⟩
  · simpa only [h0] using hf.localInverse_apply_image he hn
  · simpa only [h0] using hf.to_localInverse he hn
  · simpa only [h0] using! hs.eventually_right_inverse
  · have hi : HasFDerivAt g (e.symm : V m →L[ℝ] V m) 0 := by
      simpa only [h0] using! hs.to_localInverse.hasFDerivAt
    rw [hi.fderiv,he.fderiv]
    have heq : e.symm.toLinearEquiv.toLinearMap.comp e.toLinearEquiv.toLinearMap =
        LinearMap.id := by ext x; simp
    apply eq_inv_of_mul_eq_one_left
    change LinearMap.det e.symm.toLinearEquiv.toLinearMap *
      LinearMap.det e.toLinearEquiv.toLinearMap = 1
    rw [← LinearMap.det_comp,heq,LinearMap.det_id]

def transport (g : V m → V m) (U : Set (V m)) (a : V m → ℂ) :=
  U.indicator (fun y => |(fderiv ℝ g y).det| • a (g y))

theorem Inverse.transport_zero (H : Inverse f g) {U : Set (V m)} (hU : 0 ∈ U) (a : V m → ℂ) :
    transport g U a 0 = |(fderiv ℝ f 0).det|⁻¹ • a 0 := by
  rw [transport,indicator_of_mem hU,H.zero,H.jacobian,abs_inv]

theorem Inverse.change (H : Inverse f g) {P : V m → ℝ} {b : ℝ}
    (hd₀ : (fderiv ℝ f 0).det ≠ 0) (hP : ∀ᶠ x in 𝓝 0, P x = Q (f x) + b) :
    ∃ U : Set (V m), IsOpen U ∧ 0 ∈ U ∧ (∀ y ∈ U, ContDiffAt ℝ ∞ g y ∧ f (g y) = y ∧ (fderiv ℝ g y).det ≠ 0) ∧ ∀ (a : V m → ℂ) (h : ℝ),
      (∫ x in g '' U, phase (P x/h) * a x) =
        phase (b/h) * ∫ y, phase (Q y/h) * transport g U a y := by
  have hs := H.smooth
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by simpa [H.zero] using H.smooth.continuousAt.tendsto
  have hdet : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ g y).det) 0 :=
    smooth_det (hs.fderiv_right (by simp))
  have hd' := hdet.continuousAt.eventually (eventually_ne_nhds
    (show (fderiv ℝ g 0).det ≠ 0 by rw [H.jacobian]; exact inv_ne_zero hd₀))
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp
    ((H.right.and (hg.eventually hP)).and ((hs.eventually (by simp)).and hd'))
  have hi : Set.InjOn g U := by
    intro x hx y hy he
    exact (hU hx).1.1.symm.trans ((congrArg f he).trans (hU hy).1.1)
  have hd : ∀ x ∈ U, HasFDerivWithinAt g (fderiv ℝ g x) U x := by
    intro x hx
    exact ((hU hx).2.1.differentiableAt (by simp)).hasFDerivAt.hasFDerivWithinAt
  refine ⟨U,ho,hz,fun y hy => ⟨(hU hy).2.1.of_le (by simp),(hU hy).1.1,(hU hy).2.2⟩,?_⟩
  intro a h
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume ho.measurableSet hd hi,
    ← integral_const_mul]
  have he : (fun y => phase (b/h) * (phase (Q y/h) * transport g U a y)) =
      U.indicator (fun y => phase (b/h) * (phase (Q y/h) *
        (|(fderiv ℝ g y).det| • a (g y)))) := by
    funext y
    by_cases hy : y ∈ U <;> simp [transport,hy]
  rw [he,integral_indicator ho.measurableSet]
  apply setIntegral_congr_fun ho.measurableSet
  intro y hy
  dsimp only
  rw [(hU hy).1.2,(hU hy).1.1,add_div,phase_add]
  simp only [Complex.real_smul]
  ring

end Polygon.Transfer.NormalForm.Sectors.Chain.Positive

