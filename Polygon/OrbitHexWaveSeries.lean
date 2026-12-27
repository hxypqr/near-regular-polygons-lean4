import Polygon.OrbitHexWaveCauchy

/-! Summing the Fourier modes on an open real interval, so that both
endpoints of the interpolation interval are covered. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Metric
open scoped ContDiff

namespace Resolution

variable {h c B : ℝ} {A : ℕ → ℝ} {T : ℝ → ℂ} (D : Resolution h c B A T)
    (hh : 0 < h) (hc : 0 < c) (hB : 0 ≤ B)

include hh hc hB

lemma series_sum (m : ℕ) {t : ℝ} (ht : t ∈ window) :
    Summable fun k => iteratedDeriv m (D.term k) t := by
  apply Summable.of_norm_bounded (summand_sum.mul_left (constant c B A m / h^6))
  exact fun k => (D.term_bound hh hc hB m k t ht).1

lemma series_deriv (m : ℕ) {t : ℝ} (ht : t ∈ window) :
    HasDerivAt (fun s => ∑' k, iteratedDeriv m (D.term k) s)
      (∑' k, iteratedDeriv (m+1) (D.term k) t) t := by
  exact hasDerivAt_tsum_of_isPreconnected
    (summand_sum.mul_left (constant c B A (m+1) / h^6)) isOpen_Ioo
    (convex_Ioo _ _).isPreconnected (fun k s hs => (D.term_bound hh hc hB m k s hs).2)
    (fun k s hs => (D.term_bound hh hc hB (m+1) k s hs).1)
    ht (D.series_sum hh hc hB m ht) ht

lemma series_eq (m : ℕ) {t : ℝ} (ht : t ∈ window) :
    iteratedDeriv m T t = ∑' k, iteratedDeriv m (D.term k) t := by
  induction m generalizing t with
  | zero => simp only [iteratedDeriv_zero];exact D.evaluation t ht
  | succ m ih =>
    rw [iteratedDeriv_succ]
    apply HasDerivAt.deriv
    apply (D.series_deriv hh hc hB m ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact ih hs

include D in
lemma smooth : ContDiffOn ℝ ∞ T window := by
  apply contDiffOn_of_differentiableOn_deriv
  intro m _ t ht
  have hw : DifferentiableAt ℝ (iteratedDeriv m T) t := by
    apply HasDerivAt.differentiableAt
    apply (D.series_deriv hh hc hB m ht).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact D.series_eq hh hc hB m hs
  exact hw.differentiableWithinAt.congr (iteratedDerivWithin_of_isOpen isOpen_Ioo)
    (iteratedDerivWithin_of_isOpen isOpen_Ioo ht)

include D in
lemma total (m : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖iteratedDerivWithin m T (Set.Icc 0 1) t‖ ≤
      (constant c B A m * ∑' k, summand k) * h^(-(6:ℝ)) := by
  have hw := on_window t ht
  have hd := (D.smooth hh hc hB).contDiffAt (isOpen_Ioo.mem_nhds hw)
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (hd.of_le (WithTop.coe_le_coe.mpr le_top)) ht,D.series_eq hh hc hB m hw]
  apply le_trans (norm_tsum_le_tsum_norm (D.series_sum hh hc hB m hw).norm)
  refine ((D.series_sum hh hc hB m hw).norm.tsum_le_tsum
    (fun k => (D.term_bound hh hc hB m k t hw).1)
    (summand_sum.mul_left (constant c B A m / h^6))).trans ?_
  rw [tsum_mul_left,Real.rpow_neg hh.le,show (6:ℝ) = ↑(6:ℕ) by norm_num,
    Real.rpow_natCast]
  exact le_of_eq (by ring)

end Resolution

theorem loss_of_series {T : ℝ → ℝ → ℂ} {c B : ℝ} {A : ℕ → ℝ}
    (hc : 0 < c) (hB : 0 ≤ B)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), Nonempty (Resolution t c B A (T t))) : Loss6 T := by
  intro m
  refine ⟨Resolution.constant c B A (m+1) * ∑' k, summand k,?_⟩
  filter_upwards [h,self_mem_nhdsWithin] with t ht hp
  obtain ⟨D⟩ := ht
  exact ⟨((D.smooth hp hc hB).mono (fun _ hz => on_window _ hz)).of_le
    (WithTop.coe_le_coe.mpr le_top),fun _ hs => D.total hp hc hB (m+1) hs⟩

end Polygon.Hexagon.Packet
