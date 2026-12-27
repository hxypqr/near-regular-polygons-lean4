import Polygon.OrbitHexWaveSommerfeldUnique
import Polygon.OrbitHexWaveSommerfeldPrimitive
import Polygon.OrbitHexWaveRegionResponse

/-! The retarded physical primitive is characterized by the same
Gaussian derivative tests as the explicit cone and image kernels. -/
noncomputable section
namespace Polygon
open Real Filter Topology Set MeasureTheory
namespace CornerRate.Angle.Sommerfeld

theorem testing_unique_complex {f g : ℝ → ℂ}
    (hf : ∀ a : ℝ, 0 < a → IntegrableOn (fun t => testing a t • f t) (Ioi (0:ℝ)))
    (hg : ∀ a : ℝ, 0 < a → IntegrableOn (fun t => testing a t • g t) (Ioi (0:ℝ)))
    (h : ∀ a : ℝ, 0 < a → (∫ t in Ioi (0:ℝ), testing a t • f t) =
                            ∫ t in Ioi (0:ℝ), testing a t • g t) :
    f =ᵐ[volume.restrict (Ioi (0:ℝ))] g := by
  have H (L : ℂ →L[ℝ] ℝ) : (L ∘ f) =ᵐ[volume.restrict (Ioi (0:ℝ))] (L ∘ g) := by
    apply testing_unique
    · intro a ha
      simpa only [IntegrableOn,Function.comp_def,map_smul,smul_eq_mul] using L.integrable_comp (hf a ha)
    · intro a ha
      simpa only [IntegrableOn,Function.comp_def,map_smul,smul_eq_mul] using L.integrable_comp (hg a ha)
    intro a ha
    have he := L.integral_comp_comm (hf a ha)
    rw [h a ha,← L.integral_comp_comm (hg a ha)] at he
    simpa only [Function.comp_def,map_smul,smul_eq_mul] using he
  filter_upwards [H Complex.reCLM,H Complex.imCLM] with t hr hi
  exact Complex.ext hr hi

end CornerRate.Angle.Sommerfeld

namespace Hexagon.Packet.Spectral.Region
open Weierstrass CornerRate.Angle.Sommerfeld

variable {a B : ℝ} {f : ℝ → Ambient}

lemma coeff_pair (_ha : 0 < a) (t : ℝ) :
    coeff a t + coeff a t = (CornerRate.Angle.Sommerfeld.density a t:ℂ) := by
  have hz : Z a = 2*√(π*a) := by
    rw [Z,b,div_div_eq_mul_div,div_one,show π*(4*a) = 4*(π*a) by ring,sqrt_mul (by norm_num),
      show √4 = 2 by norm_num]
  have he : -(b a)*t^2 = -(t^2/(4*a)) := by rw [b];ring
  rw [coeff,Weierstrass.weight,hz,he,CornerRate.Angle.Sommerfeld.density]
  push_cast
  ring

lemma even_integral (ha : 0 < a) (hc : Continuous f) (he : ∀ t, f |t| = f t)
    (hb : ∀ t, ‖f t‖ ≤ B) : (∫ t, coeff a t • f t) =
      ∫ t in Ioi (0:ℝ), CornerRate.Angle.Sommerfeld.density a t • f t := by
  let F := fun t => coeff a t • f t
  have hi : Integrable F := signal_integrable hc hb ha
  have hneg (t : ℝ) : F (-t) = F t := by
    have h : f (-t) = f t := by rw [← he (-t),abs_neg,he]
    simp [F,coeff,Weierstrass.weight,h]
  have hcancel := integral_comp_neg_Iic 0 F
  simp_rw [hneg,neg_zero] at hcancel
  calc
    _ = (∫ t in Iic (0:ℝ), F t) + ∫ t in Ioi (0:ℝ), F t := by
      rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hi.integrableOn hi.integrableOn,Iic_union_Ioi,Measure.restrict_univ]
    _ = _ := by
      rw [hcancel,← integral_add hi.integrableOn hi.integrableOn]
      apply integral_congr_ae
      filter_upwards with t
      unfold F
      rw [← add_smul,coeff_pair ha,RCLike.real_smul_eq_coe_smul (K:=ℂ)]
      rfl

variable (S : Region) {m : FilterMask} {r : ℝ} {c : Plane}

theorem anti_heat_integrable (hm : m.InBall c r) (hr : 0 < r) (ha : 0 < a) (v : Ambient) :
    IntegrableOn (fun t => testing a t • anti (fun s => S.wave m s v) t) (Ioi (0:ℝ)) :=
  (anti_int ha (S.wave_strong hm hr v) (fun t => S.wave_bound hm hr t v)).2

theorem anti_heat_identity (hm : m.InBall c r) (hr : 0 < r) (ha : 0 < a) (v : Ambient) :
    ∀ᵐ x ∂volume, (∫ t in Ioi (0:ℝ), testing a t • anti (fun s => S.wave m s v) t) x =
      ∫ y, (S.kernel a x y:ℂ) * (m.multiplier v) y := by
  have hc := S.wave_strong hm hr v
  have hb := fun t => S.wave_bound hm hr t v
  have he (s : ℝ) : S.wave m |s| v = S.wave m s v := DFunLike.congr_fun (S.wave_abs hm hr s) v
  rw [anti_average ha hc hb,← even_integral ha hc he hb]
  exact S.heat_identity hm hr ha v

end Hexagon.Packet.Spectral.Region
end Polygon
