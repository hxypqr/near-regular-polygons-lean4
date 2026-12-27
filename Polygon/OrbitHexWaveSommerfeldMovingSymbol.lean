import Polygon.OrbitHexWaveSommerfeldMovingCut

/-! All frequency derivatives of the truncated multiplier have
polynomial growth uniformly in the position, scale, and travel time. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}

theorem symbol_bound (hr : 0 < r) (R : ℝ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ : Plane, ‖ξ‖ ∈ Icc r R →
      ∀ t : ℝ, |t| ≤ R → ∀ s ∈ Ioo (0:ℝ) (r/4), ∀ η : Plane,
        ‖iteratedFDeriv ℝ k (symbol hr ξ s t) η‖ ≤ M*(1+‖η‖)^k := by
  choose C hC hc using mask_jets hr
  choose M hM hm using drift_bound hr R
  let B := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * C j * M (k-j)
  have hB : 0 ≤ B := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (hC _)) (hM _)
  refine ⟨B,hB,fun ξ hξ t ht s hs η => ?_⟩
  rcases le_or_gt (s * ‖η‖) (r/4) with he|he
  · let U := {y : Plane | |s| * ‖y‖ < ‖ξ‖}
    have hu : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hη : η ∈ U := by
      change |s| * ‖η‖ < ‖ξ‖
      rw [abs_of_pos hs.1]
      linarith [hξ.1]
    have hd : ContDiffOn ℝ ∞ (drift ξ s t) U :=
      fun _ hv => (drift_smooth hv t).contDiffWithinAt
    have hx (f : Plane → ℂ) (l : ℕ) :
        iteratedFDerivWithin ℝ l f U η = iteratedFDeriv ℝ l f η :=
      iteratedFDerivWithin_of_isOpen l hu hη
    have hb := norm_iteratedFDerivWithin_mul_le (mask_smooth hr s).contDiffOn hd
      hu.uniqueDiffOn hη (n:=k) (WithTop.coe_le_coe.mpr le_top)
    simp only [hx] at hb
    refine hb.trans ?_
    unfold B
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc _ (M _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hc _ s hs η) (by positivity))
      ((hm _ ξ hξ t ht s hs η he).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (Nat.sub_le k j)) (hM _)))
      (norm_nonneg _) (mul_nonneg (by positivity) (hC _))
  have hp := notMem_tsupport_iff_eventuallyEq.mpr (symbol_far hr hs.1 he ξ t)
  have hz : iteratedFDeriv ℝ k (symbol hr ξ s t) η = 0 := by
    by_contra hn
    exact hp (support_iteratedFDeriv_subset k hn)
  rw [hz,norm_zero]
  positivity

lemma symbol_annulus (hr : 0 < r) (hs : 0 < s) (hξ : ‖ξ‖ ∈ Icc r R)
    (hne : symbol hr ξ s t η ≠ 0) :
    ‖ξ+s • η‖ ∈ Icc (r/2) (2*R) := by
  have h : s*‖η‖ < r/4 := by
    by_contra! hh
    exact hne (by rw [symbol,mask_zero hr hs hh,zero_mul])
  have he : ‖s • η‖ < r/4 := by rwa [norm_smul,Real.norm_of_nonneg hs.le]
  constructor
  · have hb := norm_sub_norm_le ξ (-(s • η))
    rw [sub_neg_eq_add,norm_neg] at hb
    linarith [hξ.1]
  linarith [norm_add_le ξ (s • η),hξ.2,hξ.1]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

