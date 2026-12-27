import Polygon.OrbitAngleSommerfeld
import Polygon.OrbitSquareSine

/-! # A pointwise sector kernel input

This is the usual separated Dirichlet series in a single infinite
sector. The formula is only needed on the diagonal and at unit time.
The normalization 4π/(π−δ) divides the time-one kernel for the
generator Δ/2 by the free diagonal 1/(2π).
-/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def mode (δ u : ℝ) (n : ℕ) (a : ℝ) :=
  4*π/(π-δ) * exp (-u) * bessel (order (Angles.ratio δ) n) u *
    sin (order (Angles.ratio δ) n * a)^2

def SectorDiagonal : Prop := ∀ δ ∈ Ioo 0 π, ∀ᵐ u ∂ray,
  ∀ᵐ a ∂volume.restrict (Ioo 0 (π-δ)),
    HasSum (fun n : ℕ => mode δ u n a) (survivor δ 0 (distances δ (a,u)))

variable {δ u : ℝ}

lemma mode_integral (hd : δ ∈ Ioo 0 π) (u : ℝ) (n : ℕ) :
    (∫ a in Ioo 0 (π-δ), mode δ u n a) =
    2*π * exp (-u) * bessel (order (Angles.ratio δ) n) u := by
  have hp := sub_pos.mpr hd.2
  have hq : Angles.ratio δ = π/(π-δ) := by
    rw [Angles.ratio,show 1-δ/π = (π-δ)/π by field_simp,inv_div]
  have hs : (∫ a in Ioo 0 (π-δ), sin (order (Angles.ratio δ) n * a)^2) = (π-δ)/2 := by
    have hh := Square.Sine.orthogonal_Icc (Nat.succ_pos n) (Nat.succ_pos n)
    rw [if_pos rfl,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one] at hh
    rw [← integral_Icc_eq_integral_Ioo,integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hp.le]
    let f := fun x => Square.Sine.wave (n+1) x * Square.Sine.wave (n+1) x
    have he : (fun a => sin (order (Angles.ratio δ) n * a)^2) =
        (fun a => f ((π-δ)⁻¹ * a)) := by
      funext a
      unfold f Square.Sine.wave order
      rw [hq,sq]
      push_cast
      ring_nf
    rw [he,intervalIntegral.integral_comp_mul_left f (inv_ne_zero hp.ne'),mul_zero,
      inv_mul_cancel₀ hp.ne',inv_inv,smul_eq_mul]
    unfold f
    rw [hh]
    ring
  unfold mode
  rw [integral_const_mul,hs]
  field_simp
  ring

lemma mode_pos (hd : δ ∈ Ioo 0 π) (hu : 0 < u) (n : ℕ) (a : ℝ) :
    0 ≤ mode δ u n a := by
  have h := bessel_nonneg _ hu (order_one (ratio_one hd) n)
  have hp := sub_pos.mpr hd.2
  unfold mode
  positivity

lemma mode_continuous (δ u : ℝ) (n : ℕ) : Continuous (mode δ u n) := by
  unfold mode; fun_prop

theorem SectorDiagonal.angular (h : SectorDiagonal) : AngularExpansion := by
  intro δ hd
  filter_upwards [h δ hd,ae_restrict_mem measurableSet_Ioi] with u he (hu : 0 < u)
  haveI := bridge.prob
  let μ := volume.restrict (Ioo 0 (π-δ))
  let F := fun N a => ∑ n ∈ Finset.range N, mode δ u n a
  have hf (n : ℕ) : Integrable (mode δ u n) μ :=
    ((mode_continuous δ u n).continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have h₁ (N : ℕ) : Integrable (F N) μ := integrable_finsetSum _ (fun i _ => hf i)
  have h₂ (N : ℕ) : ∀ᵐ a ∂μ, ‖F N a‖ ≤ 1 := by
    filter_upwards [he] with a ha
    have hz : 0 ≤ F N a := Finset.sum_nonneg fun n _ => mode_pos hd hu n a
    rw [Real.norm_of_nonneg hz]
    have hb := ha.summable.sum_le_tsum (Finset.range N) (fun n _ => mode_pos hd hu n a)
    rw [ha.tsum_eq] at hb
    exact hb.trans measureReal_le_one
  have h₃ := tendsto_integral_of_dominated_convergence (μ:=μ) (F:=F)
    (f:=fun a => survivor δ 0 (distances δ (a,u))) (fun _ => (1:ℝ))
    (fun N => (h₁ N).aestronglyMeasurable) (integrable_const 1) h₂
    (he.mono (fun _ ha => ha.tendsto_sum_nat))
  let f := fun n => 2*π*exp (-u) * bessel (order (Angles.ratio δ) n) u
  have hsum : HasSum f (Angle.angular δ u) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun n => show 0 ≤ f n by
      have h := bessel_nonneg _ hu (order_one (ratio_one hd) n)
      unfold f
      positivity) _).mpr
    apply h₃.congr'
    filter_upwards with N
    unfold F μ
    rw [integral_finsetSum _ (fun i _ => hf i)]
    exact Finset.sum_congr rfl fun n _ => mode_integral hd u n
  exact hsum.tsum_eq.symm.trans tsum_mul_left

theorem SectorDiagonal.classical (h : SectorDiagonal) : ClassicalPolygon := h.angular.classical

end CornerRate.Angle
end Polygon
