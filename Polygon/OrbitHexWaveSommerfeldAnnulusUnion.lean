import Polygon.OrbitHexWaveSommerfeldAnnulusSlot

/-! Angular windows with arbitrary finite lists of centers.
Overlap is allowed, and no separation of centers is required. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate CornerRate.Sector
open CornerRate.Angle.Sommerfeld
variable {δ R a b h d C : ℝ}

open Tail Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window

def cover (S : Finset ℝ) (δ R a : ℝ) (f : ℝ → ℝ) (x : Plane) :=
  ∑ b ∈ S, cap δ R a b f x

variable {S U : Finset ℝ} {M : ℝ} {f : ℝ → ℝ}

lemma cover_nonneg (hf : ∀ v, 0 ≤ f v) (x : Plane) : 0 ≤ cover S δ R a f x :=
  Finset.sum_nonneg fun _ _ => cap_nonneg hf x

lemma cover_integrable (hf : Continuous f) : Integrable (cover S δ R a f) :=
  integrable_finsetSum _ (fun _ _ => cap_integrable hf)

lemma cover_major {x : Plane} (hx : ∃ b ∈ S, x ∈ tube δ R a b) (hf : ∀ v, 0 ≤ f v) :
    f (‖x‖^2) ≤ cover S δ R a f x := by
  obtain ⟨b,hb,hx⟩ := hx
  have h : f (‖x‖^2) = cap δ R a b f x := by rw [cap,indicator_of_mem hx]
  rw [h]
  exact Finset.single_le_sum (f:=fun b => cap δ R a b f x) (fun _ _ => cap_nonneg hf x) hb

lemma cover_mass (hf : Continuous f) (hM : (S.card : ℝ)*a ≤ M)
    {L : ℝ} (hL : 0 ≤ L) (h : ∀ b, (∫ x, cap δ R a b f x) ≤ a*L) :
    (∫ x, cover S δ R a f x) ≤ M*L := by
  unfold cover
  rw [integral_finsetSum _ (fun _ _ => cap_integrable hf)]
  refine (Finset.sum_le_sum (fun b _ => h b)).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc]
  exact mul_le_mul_of_nonneg_right hM hL

variable {F : Plane → Plane} {T : ℝ} {K : SpatialKernel} {A : Operators Ambient}

structure Multi (F : Plane → Plane) (δ R a M : ℝ) (S U : Finset ℝ)
    (h T C : ℝ) (K : SpatialKernel) : Prop extends Spread F δ R h T C K where
  width : 0 < a
  total : 0 < M
  left : (S.card : ℝ)*a ≤ M
  right : (U.card : ℝ)*a ≤ M
  covers : ∀ x y, K x y ≠ 0 →
    (∃ b ∈ S, F x ∈ tube δ R a b) ∧ (∃ b ∈ U, F y ∈ tube δ R a b)

namespace Multi

variable (H : Multi F δ R a M S U h T C K)
include H

lemma swap : Multi F δ R a M U S h T C (fun x y => K y x) where
  preserve := H.preserve
  embed := H.embed
  gap := H.gap
  radius := H.radius
  step := H.step
  cost := H.cost
  active x y hxy := by
    obtain ⟨hx,hy,hr,hs,hb⟩ := H.active y x hxy
    rw [add_comm ‖F x‖]
    exact ⟨hy,hx,hs,hr,hb⟩
  width := H.width
  total := H.total
  left := H.right
  right := H.left
  covers x y hxy := (H.covers y x hxy).symm

lemma row (hm : Measurable (Function.uncurry K)) (x : Plane) :
    Integrable (fun y => ‖K x y‖) ∧ (∫ y, ‖K x y‖) ≤ C * mass R * M := by
  let d := T-‖F x‖
  let g := cover U δ R a (band R h d)
  have hi : Integrable (fun y => C * g (F y)) :=
    (H.preserve.integrable_comp_of_integrable (cover_integrable band_cont)).const_mul _
  have he (y : Plane) : ‖K x y‖ ≤ C * g (F y) := by
    by_cases hxy : K x y = 0
    · rw [hxy,norm_zero]
      exact mul_nonneg H.cost.le (cover_nonneg (band_pos H.radius H.step.1) _)
    obtain ⟨_,_,_,hr,hb⟩ := H.active x y hxy
    rw [show ‖F x‖+‖F y‖-T = ‖F y‖-d by unfold d;ring] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left
      ((band_bound H.radius H.step.1 (norm_nonneg _) hr).trans
        (cover_major (H.covers x y hxy).2 (band_pos H.radius H.step.1))) H.cost.le)
  have hf : Integrable (fun y => ‖K x y‖) := hi.mono'
    (hm.of_uncurry_left.norm.aestronglyMeasurable)
    (Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (norm_nonneg _)];exact he y)
  refine ⟨hf,(integral_mono hf hi he).trans ?_⟩
  rw [integral_const_mul,H.preserve.integral_comp H.embed,mul_right_comm,mul_assoc]
  exact mul_le_mul_of_nonneg_left (cover_mass band_cont H.right (mass_pos H.radius).le
    (fun _ => peaked_mass H.gap H.width H.radius H.step.1)) H.cost.le

lemma norm (hk : Controlled K) (hA : Acts K A) : ‖A‖ ≤ C * mass R * M := by
  have hv := H.row hk.1
  have hw := H.swap.row (hk.1.comp measurable_swap)
  exact hA.schur ⟨hk.1.aestronglyMeasurable,fun x => (hv x).1,fun y => (hw y).1,
    fun x => (hv x).2,fun y => (hw y).2⟩ (mul_pos (mul_pos H.cost
      (mass_pos H.radius)) H.total)

lemma peak (x y : Plane) :
    ‖K x y‖ ≤ (5*C/h) * cover S δ R a (fun _ => 1) (F x) := by
  have hh := H.step.1
  have hc := H.cost
  by_cases he : K x y = 0
  · rw [he,norm_zero]
    exact mul_nonneg (by positivity) (cover_nonneg (fun _ => zero_le_one) _)
  have hp := H.toSpread.whole.peak x y
  obtain ⟨hx,_,_⟩ := H.toSpread.whole.active x y he
  rw [cap,indicator_of_mem hx] at hp
  exact hp.trans (mul_le_mul_of_nonneg_left
    (cover_major (H.covers x y he).1 (fun _ => zero_le_one)) (by positivity))

lemma square (hk : Controlled K) (hA : Acts K A) :
    Square A ((5*C^2*mass R*R^2)*M^2/h) := by
  let g := cover S δ R a (fun _ => 1)
  have hh := H.step.1
  have hc := H.cost
  have ha := H.total
  have hm := mass_pos H.radius
  have hi : Integrable (fun x => (5*C/h * (C*mass R*M)) * g (F x)) :=
    (H.preserve.integrable_comp_of_integrable (cover_integrable continuous_const)).const_mul _
  refine hA.square_of_rows hk hi ?_ ?_
  · rw [integral_const_mul,H.preserve.integral_comp H.embed]
    refine (mul_le_mul_of_nonneg_left (cover_mass continuous_const H.left (sq_nonneg _)
      (fun _ => flat_mass H.gap H.width))
      (by positivity : 0 ≤ 5*C/h * (C*mass R*M))).trans (le_of_eq ?_)
    ring
  intro x
  obtain ⟨hi,hb⟩ := H.row hk.1 x
  have hg : 0 ≤ g (F x) := cover_nonneg (fun _ => zero_le_one) _
  refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => sq_nonneg _)
    (hi.const_mul (5*C/h*g (F x))) ?_).trans ?_
  · filter_upwards with y
    rw [sq]
    exact mul_le_mul_of_nonneg_right (H.peak x y) (norm_nonneg _)
  rw [integral_const_mul,mul_right_comm (5*C/h) (C*mass R*M)]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

end Multi

end Polygon.Transfer.NormalForm.Sectors.Annulus

