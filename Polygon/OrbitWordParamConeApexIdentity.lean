import Polygon.OrbitWordParamConeApexSmooth

/-! # Exact rescaled kernel identity, including arbitrarily short radii -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Apex
open Slab

variable (χ : ContDiffBump (0:ℝ)) {τ Q : ℝ}

lemma high_eq (u : Angle) (R t : ℝ) (ht : 0 < τ) (hQ : τ*Q = D R t)
    (hD : 0 < D R t) (v : ℝ) (hv : 0 < v) :
    high χ (enlarge (u,R,τ),v) t =
      ↑((√τ)⁻¹ * ((1-χ (τ*(Q*v))) * kernel u (Q*v))) := by
  have hh : D R t * v / τ = Q*v := by rw [←hQ,mul_assoc,mul_div_cancel_left₀ _ ht.ne']
  simp only [high,enlarge]
  rw [← radial_eq ht (mul_pos hD hv),hh,←hQ,mul_assoc τ Q v,mul_left_comm]

lemma scalar_integral (f : ℝ → ℝ) (g : ℝ → ℝ) :
    (∫ q in Ioc a b, f q • (g q : ℂ)) = ↑(∫ q in Ioc a b, f q * g q) := by
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards with q
  simp only [Complex.ofReal_mul,Complex.real_smul]

def shape (z : Rays) : Shape := (z.1,z.2.1+z.2.2,z.2.1*z.2.2)

lemma integral_eq (u : Angle) (R t : ℝ) (ht : 0 < τ) (hQ : τ*Q = D R t)
    (hD : 0 < D R t) :
    (∫ v in Ioc (0:ℝ) 1, Front.weight v • high χ (enlarge (u,R,τ),v) t) =
      ↑((√τ)⁻¹ * CornerRate.Angle.Sommerfeld.average (fun q =>
        (1-χ (τ*q)) * kernel u q) Q) := by
  rw [CornerRate.Angle.Sommerfeld.average,←integral_const_mul,←integral_complex_ofReal]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro v hv
  dsimp only
  rw [high_eq χ u R t ht hQ hD v hv.1,mul_left_comm (√τ)⁻¹ (Front.weight v),
    Complex.ofReal_mul (Front.weight v),Complex.real_smul]

lemma complex_split {z : Rays} {t : ℝ} (hw : 0 < z.1.1)
    (hr : 0 < z.2.1) (hs : 0 < z.2.2) (hq : χ.rOut < D (z.2.1+z.2.2) t) :
    blend (fun v => smoothPulse (Function.uncurry kernel) (z,v)) t =
      (∫ q in Ioc (0:ℝ) (χ.rOut/(z.2.1*z.2.2)), density z.1 (z.2.1*z.2.2) q •
        low χ (z.2.1+z.2.2,z.2.1*z.2.2*q) t) +
      (∫ v in Ioc (0:ℝ) 1, Front.weight v • high χ (enlarge (shape z),v) t) := by
  let τ := z.2.1*z.2.2
  have ht : 0 < τ := mul_pos hr hs
  have hQ : τ*delayed z t = D (z.2.1+z.2.2) t := by
    rw [delayed,Front.offset,add_sub_cancel,D]
    unfold τ
    field_simp
  rw [shape,integral_eq χ z.1 _ _ ht hQ (χ.rOut_pos.trans hq)]
  unfold blend smoothPulse low
  simp only [Function.uncurry_apply_pair]
  rw [Grazing.smul_average,scalar_integral,Complex.real_smul,←Complex.ofReal_mul,
    ←Complex.ofReal_add]
  have he := split χ hw ht (hQ.symm ▸ hq : χ.rOut < τ * delayed z t)
  rw [hQ] at he
  exact congrArg Complex.ofReal he

end Apex


end Polygon.Transfer.NormalForm.Cone
