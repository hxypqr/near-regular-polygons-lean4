import Polygon.OrbitWordParamConeGateResponse

/-! # Exact direct-image and diffraction split for a compact Fourier test -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
open scoped ContDiff
variable {δ a b : ℝ} {T : Plane → Plane} {f g : Plane → ℂ}

open Angle.Sommerfeld

namespace Test
variable (J : Test)

def action (F : ℝ → ℝ) : ℂ := ∫ t in J.span, J.weight t * (F t : ℂ)

lemma integrable_test {F : ℝ → ℝ}
    (hF : IntegrableOn (fun t => testing 1 t * F t) (Ioi (0:ℝ))) :
    IntegrableOn (fun t => J.weight t * (F t : ℂ)) J.span := by
  obtain ⟨C,hC,hw⟩ := J.domination
  have he : IntegrableOn (fun t => testing 1 t * F t) J.span := hF.mono_set J.subset
  have ht : Continuous (testing 1) := by unfold testing;fun_prop
  have hm : AEStronglyMeasurable F (volume.restrict J.span) := by
    have h₁ := (he.aemeasurable.div ht.aemeasurable).aestronglyMeasurable
    apply h₁.congr
    filter_upwards [ae_restrict_mem (show MeasurableSet J.span from measurableSet_Ioc)] with t h
    have hp : 0 < t := J.subset h
    exact mul_div_cancel_left₀ _ (show 0 < testing 1 t by unfold testing;positivity).ne'
  apply (he.abs.const_mul C).mono'
    (J.weight_cont.aestronglyMeasurable.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable hm))
  filter_upwards [ae_restrict_mem (show MeasurableSet J.span from measurableSet_Ioc)] with t h
  have hp : 0 < t := J.subset h
  change ‖J.weight t * (F t : ℂ)‖ ≤ _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    abs_of_pos (show 0 < testing 1 t by unfold testing;positivity),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hw t h) (abs_nonneg _)

lemma weak_pair_split (hd : δ ∈ Ioo 0 π) {x y : Plane}
    (hx : x ∈ cone δ) (hy : y ∈ cone δ) :
    J.weakKernel δ x y =
      J.action (retarded (π-δ) (azimuth x - azimuth y) ‖x‖ ‖y‖) -
      J.action (retarded (π-δ) (azimuth x + azimuth y) ‖x‖ ‖y‖) := by
  have hi (ψ : ℝ) := J.integrable_test (retarded_heat zero_lt_one (sub_pos.mpr hd.2)
    (azimuth_data hd hx).1 (azimuth_data hd hy).1 ψ).1
  simp only [weakKernel,field,id_eq,retardedPair,hx,hy,and_self,if_true,
    Complex.ofReal_sub,mul_sub,action]
  exact integral_sub (hi _) (hi _)

lemma action_retarded {w r s : ℝ} (hw : 0 < w) (hr : 0 < r) (hs : 0 < s) (ψ : ℝ) :
    J.action (retarded w ψ r s) =
      J.action (primary w ψ r s) + J.action (diffractiveWave w ψ r s) := by
  have hi := J.integrable_test (primary_heat zero_lt_one w ψ r s).1
  have hj := J.integrable_test (diffractiveWave_integrable zero_lt_one hr hs hw ψ)
  simp only [action,retarded,Complex.ofReal_add,mul_add]
  exact integral_add hi hj

lemma action_primary (w ψ r s : ℝ) :
    J.action (primary w ψ r s) =
      ∑ j ∈ Angle.Geometric.sheets (π/w) (π*ψ/w), if |imageAngle w ψ j| < π then
        J.action (geometricWave (imageDistance r s (imageAngle w ψ j))) else 0 := by
  let G (j : ℤ) (t : ℝ) := if |imageAngle w ψ j| < π then
    J.weight t * (geometricWave (imageDistance r s (imageAngle w ψ j)) t : ℂ) else 0
  have he : J.action (primary w ψ r s) =
      ∫ t in J.span, ∑ j ∈ Angle.Geometric.sheets (π/w) (π*ψ/w), G j t := by
    simp [action,primary,imageSum,G,Finset.mul_sum,apply_ite Complex.ofReal]
  have hi (j : ℤ) (_ : j ∈ Angle.Geometric.sheets (π/w) (π*ψ/w)) : IntegrableOn (G j) J.span := by
    unfold G
    split_ifs
    · exact J.integrable_test (geometricWave_integrable zero_lt_one (sqrt_nonneg _))
    · exact integrableOn_zero
  rw [he,integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold G
  split_ifs
  · rfl
  · exact integral_zero _ _

end Test

end Polygon.CornerRate.Sector
