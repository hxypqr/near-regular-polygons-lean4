import Polygon.SharpTruncateModes
import Polygon.SharpTruncateAmplitude
import Polygon.SharpTruncateSpectrum

/-! # Spectral power law for arbitrary geometric corner cuts -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set Corner
variable {n : ℕ} [NeZero n] {P : Body} {W V : Fin n → Plane} {B : Fin n → ℝ} {R : ℝ}
    (M : Model P W B V R) (D : Basis P P P)

include M in
lemma restrict_model {r : ℝ} (hr : 0 < r) (hR : r ≤ R) : Model P W B V r :=
  { M with
    radius := hr
    margin := fun i j h₁ h₂ => (add_le_add le_rfl hR).trans_lt (M.margin i j h₁ h₂) }

include M in
theorem sector_decay (i : Fin n) : Decay D (V i) (exponent W i) := by
  intro j
  obtain ⟨f,he,hc⟩ := smooth_mode D j
  have hΛ := eigen_pos P j
  have hlim : Tendsto (fun s : ℝ => eigen P j * s^2) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Continuous (fun s : ℝ => eigen P j * s^2) by fun_prop).continuousWithinAt
      (x:=0) (s:=Ioi 0) |>.tendsto
  obtain ⟨r,hl,hr,hR⟩ := ((hlim.eventually (eventually_lt_nhds zero_lt_one)).and
    (show ∀ᶠ r in 𝓝[>] (0:ℝ), r ∈ Ioo 0 R from Ioo_mem_nhdsGT M.radius)).exists
  let N := restrict_model M hr hR.le
  let S := N.chart i
  have hf := hc S (N.fits i)
  have hq : ContinuousOn (fun t => f (S.point 1 t)) (Icc 0 π) := by
    have ht : Continuous (Function.uncurry S.point) :=
      continuous_iff_continuousAt.mpr fun p => (S.smooth p.1 p.2).continuousAt
    have hx : Continuous (S.point 1) := ht.comp (continuous_const.prodMk continuous_id)
    exact hf.continuous.comp hx.continuousOn fun t ht' =>
      ⟨(1,t),⟨right_mem_Icc.mpr zero_le_one,ht'⟩,rfl⟩
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn hq
  have hb' : 0 ≤ b := (norm_nonneg _).trans (hb 0 (left_mem_Icc.mpr pi_pos.le))
  have hA := zero_le_one.trans angularCost_large
  have hρ := S.radius_pos
  refine ⟨(2:ℝ)^S.ν * (angularCost * (b / S.ρ^S.ν)), ?_⟩
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds (show (0:ℝ) < S.ρ/4 by positivity))] with h hh hs
  change 0 < h at hh
  change h < S.ρ/4 at hs
  have hv := Strict.vanish (pair_mem (mode D j))
  change ∀ᵐ x ∂volume, x ∉ interior P.pts → inclusion P (mode D j) x = 0 at hv
  rw [mode_scalar] at hv
  filter_upwards [he,hv] with p hp hz hi
  by_cases hx : p ∈ interior P.pts
  · obtain ⟨hd,θ,ht,ht'⟩ := N.polar hx i
    have hdist := mem_closedBall.mp hi
    have hsmall : dist p (V i) ∈ Ioo 0 (S.ρ/2) := ⟨hd,by linarith⟩
    have ha := amplitude hf hΛ.le hl.le (fun t ht => by
      rw [← Real.norm_eq_abs]; exact hb t ht) hsmall ht
    change p = S.vertex + dist p (V i) • Bessel.ray (S.β + θ) at ht'
    rw [← ht'] at ha
    rw [hp hx,Real.norm_eq_abs]
    refine ha.trans ((mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hd.le hdist (zero_le_one.trans S.low))
      (by positivity : 0 ≤ angularCost * (b / S.ρ^S.ν))).trans_eq ?_)
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hh.le]
    change 2^S.ν * h^S.ν * _ = _ * h^S.ν
    ring
  rw [hz hx,norm_zero]
  positivity

include M in
theorem corner_spectrum (i : Fin n) (J : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Body, Cut P K (V i) h →
      Matches P K J (A*h^(2*exponent W i)) := by
  obtain ⟨D'⟩ := basis (show P.pts ⊆ P.pts from Subset.refl _)
  exact finite_bound D' (sector_decay M D' i) (zero_lt_one.trans_le (M.low i)) J

end Polygon.Sharp.Truncate
