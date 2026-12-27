import Polygon.OrbitHexWaveSommerfeldAnnulusBand
import Polygon.OrbitHexWaveSommerfeldAnnulusHS

/-! Schur and square estimates on the original plane, for both angular windows
at a visit. All constants are independent of the window centers and time. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate CornerRate.Sector
open CornerRate.Angle.Sommerfeld
variable {δ R a b h d C : ℝ}

open Tail Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
variable {F : Plane → Plane} {b' T : ℝ} {K : SpatialKernel} {A : Operators Ambient}

structure Clipped (F : Plane → Plane) (δ R a b b' h T C : ℝ) (K : SpatialKernel) : Prop where
  preserve : MeasurePreserving F volume volume
  embed : MeasurableEmbedding F
  gap : δ ∈ Ioo (0:ℝ) π
  radius : 0 < R
  width : 0 < a
  step : h ∈ Ioc (0:ℝ) 1
  cost : 0 < C
  active : ∀ x y, K x y ≠ 0 → F x ∈ tube δ R a b ∧ F y ∈ tube δ R a b' ∧
      ‖K x y‖ ≤ C * (1 + Angle.Sommerfeld.cauchy h (‖F x‖ + ‖F y‖ - T))

namespace Clipped

variable (H : Clipped F δ R a b b' h T C K)
include H

lemma swap : Clipped F δ R a b' b h T C (fun x y => K y x) where
  preserve := H.preserve
  embed := H.embed
  gap := H.gap
  radius := H.radius
  width := H.width
  step := H.step
  cost := H.cost
  active x y hxy := by
    obtain ⟨h₁,h₂,h₃⟩ := H.active y x hxy
    rw [add_comm ‖F x‖]
    exact ⟨h₂,h₁,h₃⟩

lemma row (hm : Measurable (Function.uncurry K)) (x : Plane) :
    Integrable (fun y => ‖K x y‖) ∧ (∫ y, ‖K x y‖) ≤ C * mass R * a := by
  let d := T-‖F x‖
  let g := cap δ R a b' (band R h d)
  have hi : Integrable (fun y => C * g (F y)) :=
    (H.preserve.integrable_comp_of_integrable (cap_integrable band_cont)).const_mul _
  have he (y : Plane) : ‖K x y‖ ≤ C * g (F y) := by
    by_cases hxy : K x y = 0
    · rw [hxy,norm_zero]
      exact mul_nonneg H.cost.le (cap_nonneg (band_pos H.radius H.step.1) _)
    obtain ⟨_,hy,hb⟩ := H.active x y hxy
    have hr : ‖F y‖ ≤ R := by simpa using mem_closedBall.mp hy.1.2
    rw [show ‖F x‖+‖F y‖-T = ‖F y‖-d by unfold d;ring] at hb
    unfold g cap
    rw [indicator_of_mem hy]
    exact hb.trans (mul_le_mul_of_nonneg_left
      (band_bound H.radius H.step.1 (norm_nonneg _) hr) H.cost.le)
  have hf : Integrable (fun y => ‖K x y‖) := hi.mono'
    (hm.of_uncurry_left.norm.aestronglyMeasurable)
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)];exact he y)
  refine ⟨hf,(integral_mono hf hi he).trans ?_⟩
  rw [integral_const_mul,H.preserve.integral_comp H.embed,mul_right_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (peaked_mass H.gap H.width H.radius H.step.1) H.cost.le

lemma norm (hk : Controlled K) (hA : Acts K A) : ‖A‖ ≤ C * mass R * a := by
  have hv := H.row hk.1
  have hw := H.swap.row (hk.1.comp measurable_swap)
  exact hA.schur ⟨hk.1.aestronglyMeasurable,fun x => (hv x).1,fun y => (hw y).1,
    fun x => (hv x).2,fun y => (hw y).2⟩ (mul_pos (mul_pos H.cost
      (mass_pos H.radius)) H.width)

lemma peak (x y : Plane) :
    ‖K x y‖ ≤ (5*C/h) * cap δ R a b (fun _ => 1) (F x) := by
  have hh := H.step.1
  have hc := H.cost
  by_cases he : K x y = 0
  · rw [he,norm_zero]
    exact mul_nonneg (by positivity) (cap_nonneg (fun _ => zero_le_one) _)
  obtain ⟨hx,_,hb⟩ := H.active x y he
  rw [cap,indicator_of_mem hx,mul_one]
  refine hb.trans ?_
  unfold Angle.Sommerfeld.cauchy
  have he (v : ℝ) : (1+v^2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (sq_nonneg _))
  refine (mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_of_le_one_right (by positivity : 0 ≤ 4/h) (he _)) 1) hc.le).trans ?_
  field_simp
  linarith [H.step.2]

lemma square (hk : Controlled K) (hA : Acts K A) :
    Square A ((5*C^2*mass R*R^2)*a^2/h) := by
  let g := cap δ R a b (fun _ => 1)
  have hh := H.step.1
  have hc := H.cost
  have ha := H.width
  have hm := mass_pos H.radius
  have hi : Integrable (fun x => (5*C/h * (C*mass R*a)) * g (F x)) :=
    (H.preserve.integrable_comp_of_integrable (cap_integrable continuous_const)).const_mul _
  refine hA.square_of_rows hk hi ?_ ?_
  · rw [integral_const_mul,H.preserve.integral_comp H.embed]
    refine (mul_le_mul_of_nonneg_left (flat_mass H.gap H.width)
      (by positivity : 0 ≤ 5*C/h * (C*mass R*a))).trans (le_of_eq ?_)
    ring
  intro x
  obtain ⟨hi,hb⟩ := H.row hk.1 x
  have hg : 0 ≤ g (F x) := cap_nonneg (fun _ => zero_le_one) _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul (5*C/h*g (F x))) ?_).trans ?_
  · filter_upwards with y
    rw [sq]
    exact mul_le_mul_of_nonneg_right (H.peak x y) (norm_nonneg _)
  rw [integral_const_mul,mul_right_comm (5*C/h) (C*mass R*a)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Clipped

end Polygon.Transfer.NormalForm.Sectors.Annulus

