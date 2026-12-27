import Polygon.OrbitWordParamConeExchange
import Polygon.OrbitWordParamConeRetardedMeas
import Polygon.OrbitWordParamConeRetardedBound

/-! # The retarded representation tested on two spatial variables -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Angle.Sommerfeld

variable {T : Plane → Plane} {f g : Plane → ℂ}

def tested (δ a : ℝ) (T : Plane → Plane) (x y : Plane) (t : ℝ) : ℂ :=
  ↑(testing a t * retardedPair δ (T x) (T y) t)

lemma tested_meas (hd : δ ∈ Ioo 0 π) (a : ℝ) (hT : Measurable T)
    {Ω : Type} [MeasurableSpace Ω] {x y : Ω → Plane} {t : Ω → ℝ}
    (hx : Measurable x) (hy : Measurable y) (ht : Measurable t) :
    Measurable (fun z => tested δ a T (x z) (y z) (t z)) := by
  exact Complex.continuous_ofReal.measurable.comp
    ((show Measurable (fun z => testing a (t z)) by unfold testing;fun_prop).mul
      (retarded_pair_meas hd (hT.comp hx) (hT.comp hy) ht))

def testedRow (δ a : ℝ) (T : Plane → Plane) (f : Plane → ℂ) (x : Plane) (t : ℝ) :=
  ∫ y, f y * tested δ a T x y t

lemma measuredRow (hd : δ ∈ Ioo 0 π) (a : ℝ) (hT : Measurable T) (hf : Measurable f) :
    Measurable (Function.uncurry (testedRow δ a T f)) := by
  have h : Measurable (fun z : (Plane × ℝ) × Plane =>
      f z.2 * tested δ a T z.1.1 z.2 z.1.2) :=
    (hf.comp measurable_snd).mul (tested_meas hd a hT (measurable_fst.comp measurable_fst)
      measurable_snd (measurable_snd.comp measurable_fst))
  exact h.stronglyMeasurable.integral_prod_right'.measurable

lemma tested_data (hd : δ ∈ Ioo 0 π) (ha : 0 < a) (hT : MeasurePreserving T volume volume)
    (hf : Measurable f) (hi : Integrable f) (x : Plane) :
    IntegrableOn (testedRow δ a T f x) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), ‖testedRow δ a T f x t‖) ≤ (∫ y, ‖f y‖) * (2 * cost a (π-δ)) ∧
    (∫ t in Ioi (0:ℝ), testedRow δ a T f x t) =
      ∫ y, (kernel δ a (T x) (T y) : ℂ) * f y := by
  have hp := hT.quasiMeasurePreserving.ae (retarded_pair_heat hd (T x))
  have hm : Measurable (Function.uncurry (tested δ a T x)) :=
    tested_meas hd a hT.measurable measurable_const measurable_fst measurable_snd
  have hv : ∀ᵐ y ∂volume, IntegrableOn (tested δ a T x y) (Ioi (0:ℝ)) := by
    filter_upwards [hp] with y hy
    exact Complex.ofRealCLM.integrable_comp (hy a ha).1
  have hb (y) : (∫ t in Ioi (0:ℝ), ‖tested δ a T x y t‖) ≤ 2 * cost a (π-δ) := by
    simp only [tested,Complex.norm_real,Real.norm_eq_abs]
    exact retarded_bound hd ha _ _
  obtain ⟨h₁,h₂,h₃⟩ := exchange hf hi hm hv hb
  refine ⟨h₁,h₂,h₃.trans (integral_congr_ae ?_)⟩
  filter_upwards [hp] with y hy
  unfold tested
  rw [mul_comm,← (hy a ha).2,integral_complex_ofReal]

def pairing (δ : ℝ) (T : Plane → Plane) (f g : Plane → ℂ) (t : ℝ) :=
  ∫ x, g x * ∫ y, (retardedPair δ (T x) (T y) t : ℂ) * f y

theorem pairing_heat (hd : δ ∈ Ioo 0 π) (ha : 0 < a) (hT : MeasurePreserving T volume volume)
    (hf : Measurable f) (hi : Integrable f)
    (hg : Measurable g) (hj : Integrable g) :
    IntegrableOn (fun t => testing a t • pairing δ T f g t) (Ioi (0:ℝ)) ∧
    (∫ t in Ioi (0:ℝ), testing a t • pairing δ T f g t) =
      ∫ x, g x * ∫ y, (kernel δ a (T x) (T y) : ℂ) * f y := by
  have he : (fun t => testing a t • pairing δ T f g t) = fun t =>
      ∫ x, g x * testedRow δ a T f x t := by
    funext t
    rw [pairing,← integral_smul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Complex.real_smul,← integral_const_mul,testedRow]
    apply integral_congr_ae
    filter_upwards with y
    rw [tested,Complex.ofReal_mul]
    ring
  rw [he]
  have h := tested_data hd ha hT hf hi
  obtain ⟨h₁,_,h₃⟩ := exchange hg hj (measuredRow hd a hT.measurable hf)
    (ae_of_all _ fun x => (h x).1) (fun x => (h x).2.1)
  refine ⟨h₁,h₃.trans ?_⟩
  apply integral_congr_ae
  filter_upwards with x
  rw [(h x).2.2]

end Polygon.CornerRate.Sector
