import Polygon.OrbitWordParamConeRadialResponse
import Polygon.OrbitWordParamConeRadialMass
import Polygon.OrbitWordParamConeRadialLocal

/-! # Uniform localization of the signed angular integral at q = 1 -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Metric Transfer.NormalForm.Cone

def near (ε : ℝ) := {v : ℝ × ℝ | |v.1-1| < ε}

lemma near_meas (ε : ℝ) : MeasurableSet (near ε) :=
  measurableSet_lt (measurable_fst.sub measurable_const).abs measurable_const

lemma drop_far {δ α β : ℝ} (hd : δ ∈ Ioc (0:ℝ) (π/2))
    (ha : α ∈ Ioo (0:ℝ) (π-δ)) (hb : β ∈ Ioo (0:ℝ) (π-δ))
    {ε B : ℝ} (hB : 0 ≤ B) (W : Slab) (x y h p t : ℝ)
    (he : ∀ q : ℝ, -1 ≤ q → ε ≤ |q-1| → ‖W.planar (chord x y q) h p t‖ ≤ B) :
    ‖W.radialPair δ α β x y h p t -
        ∫ v in near ε, response W x y h p t v ∂angles δ α β‖ ≤ 38*B := by
  obtain ⟨hi,hm⟩ := angles_mass hd ha hb
  have hd' : δ ∈ Ioo (0:ℝ) π := ⟨hd.1,hd.2.trans_lt (half_lt_self pi_pos)⟩
  obtain ⟨hj,hv⟩ := paired_response W hd' α β x y h p t
  rw [←hv,←integral_indicator (near_meas ε),
    ←integral_sub hj (hj.indicator (near_meas ε))]
  refine (norm_integral_le_of_norm_le (hi.mul_const B) ?_).trans ?_
  · filter_upwards [angles_support δ α β] with v hq
    by_cases hh : v ∈ near ε
    · rw [indicator_of_mem hh,sub_self,norm_zero]
      exact mul_nonneg (abs_nonneg _) hB
    rw [indicator_of_notMem hh,sub_zero,response,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (he _ hq (le_of_not_gt hh)) (abs_nonneg _)
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right hm hB

theorem localized (hr : 0 < r) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ W : Slab, r+s-d < W.lo → W.hi < r+s+d →
      ∀ b : ℝ, 0 < b → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ δ ∈ Ioc (0:ℝ) (π/2), ∀ α ∈ Ioo (0:ℝ) (π-δ), ∀ β ∈ Ioo (0:ℝ) (π-δ),
      ∀ x ∈ closedBall r d, ∀ y ∈ closedBall s d, ∀ h : ℝ, 0 < h →
        ∀ p : ℝ, b ≤ |p| → ∀ t : ℝ,
          ‖W.radialPair δ α β x y h p t -
            ∫ v in near ε, response W x y h p t v ∂angles δ α β‖ ≤ C*h^k := by
  obtain ⟨d,hd,hh⟩ := outside hr hs hε
  refine ⟨d,hd,fun W hl hu b hb k => ?_⟩
  obtain ⟨C,hC,hc⟩ := hh W hl hu b hb k
  refine ⟨38*C,by positivity,fun δ hδ α ha β hb x hx y hy h hh p hp t => ?_⟩
  rw [mul_assoc]
  exact drop_far hδ ha hb (by positivity) _ _ _ _ _ _ (fun q hq hu =>
    hc x hx y hy q hq hu h hh p hp t)
end Polygon.CornerRate.Sector.Radial
