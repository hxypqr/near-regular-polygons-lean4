import Polygon.TailContour
import Polygon.OrbitEdgeProjection
import Polygon.WaveMirror

/-! Large-time decay of every marked derivative of the tail above a
fixed spectral gap from the very same uniform contours. -/
noncomputable section
namespace Polygon
namespace Transfer
open Wave Real Filter Topology Finset Module Metric Tail OrbitMark
open scoped ContDiff

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma part_eq {f : E → ℝ} {P : FormalMultilinearSeries ℝ E ℝ}
    (hf : HasFPowerSeriesAt f P 0) (j : ℕ) (x : E) :
    part f j x = P j (fun _ => x) := by
  have hu : HasFPowerSeriesAt f P (line x 0) := by rw [map_zero]; exact hf
  have hv := hu.compContinuousLinearMap (u := line x) (x := 0)
  have hq := congrArg (fun W : FormalMultilinearSeries ℝ ℝ ℝ => W.coeff j)
    (hv.analyticAt.hasFPowerSeriesAt.eq_formalMultilinearSeries hv)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at hq
  have hs : ContDiffAt ℝ (j:ℕ) f 0 := hf.analyticAt.contDiffAt
  rw [← coeff_line hs x,Wave.coeff,iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc zero_lt_one) (smooth_line hs x) (Set.left_mem_Icc.mpr zero_le_one)]
  rw [hq]
  change P j (line x ∘ (fun _ => (1:ℝ))) = _
  simp [Function.comp_def,line_apply]

lemma jet_eq {f : E → ℝ} {P : FormalMultilinearSeries ℝ E ℝ}
    (hf : HasFPowerSeriesAt f P 0) (k : ℕ) : jet k f = OrbitFactor.jet k P := by
  funext x
  rw [jet,Finset.sum_apply,OrbitFactor.jet]
  exact sum_congr rfl fun j _ => part_eq hf j x

def contourConstant : ℝ := ‖(2:ℂ)*Complex.I‖ * (‖Tail.lo‖ + ‖hi‖)

set_option maxHeartbeats 900000 in
lemma contour_le {t : ℝ} (ht : 0 < t) (ht' : 1 ≤ t) :
    ‖contour ht‖ ≤ contourConstant := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by unfold contourConstant; positivity)
  intro P
  have hl : ‖laplace ht lo_re P.1‖ ≤ ‖P‖ :=
    (ray_bound ht lo_re _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ ht')).trans (norm_fst_le P))
  have hu : ‖laplace ht hi_re P.2‖ ≤ ‖P‖ :=
    (ray_bound ht hi_re _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (inv_le_one_of_one_le₀ ht')).trans (norm_snd_le P))
  change ‖((2:ℂ)*Complex.I) • (Tail.lo • laplace ht lo_re P.1 - hi • laplace ht hi_re P.2)‖ ≤ _
  rw [norm_smul,contourConstant,mul_assoc,add_mul]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,norm_smul]
  exact add_le_add (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
    (mul_le_mul_of_nonneg_left hu (norm_nonneg _))


variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}

set_option maxHeartbeats 1000000 in
lemma late (Z : Contours hn hR J) (i k : ℕ) (x : space n) (b : ℝ)
    (hb : b < gapHeight R i) :
    Tendsto (fun t => exp (b*t) *
      (part (full hn hR t) k x - part (OrbitFactor.finiteTrace hn hR i t) k x))
      atTop (𝓝 0) := by
  let H := gapHeight R i
  obtain ⟨c,A,hc,hA⟩ := Z.traces
  obtain ⟨F,hF,hbnd,hr⟩ := hA H (Or.inr ⟨i,rfl⟩)
  let r := window (lineScale c (J x)) H
  have hh : 0 < H := gapHeight_pos _ _
  have hrp : 0 < r := div_pos (lineScale_pos hc _) (by positivity)
  have mt := (HeatSpan.exp_power _ (sub_pos.mpr hb) 0).const_mul
    ((contourConstant * |A|) * (1+H)^2 / r^k)
  rw [mul_zero] at mt
  apply squeeze_zero_norm' _ mt
  filter_upwards [eventually_ge_atTop (1:ℝ)] with t ht'
  have ht : 0 < t := lt_of_lt_of_le one_pos ht'
  have ext : Extends J (fun z => above (OrbitFactor.body hn hR z) t H) (window c H)
      (majorant t (contourConstant * |A|) H) := by
    refine ⟨transform ht H ∘ F,fun z hz => ((transform ht H).analyticAt _).comp (hF z hz),
      fun z hz => ?_,hr t ht⟩
    apply (transform_bound ht _ (hbnd z hz)).trans
    apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    exact (mul_le_mul_of_nonneg_left (le_abs_self A) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (contour_le ht ht') (abs_nonneg A))
  obtain ⟨G,hG,hgb,he⟩ := ext.line hc hh.le x
  have hf := Z.disks.heat ht
  have hp := Z.disks.estimates.finite i t ht
  have hf' := hf.sub hp
  have hline : AnalyticAt ℝ ((full hn hR t - OrbitFactor.finiteTrace hn hR i t) ∘ line x) 0 :=
    AnalyticAt.comp (by rw [map_zero]; exact hf') ((line x).analyticAt 0)
  have htend := (line x).continuous.tendsto' 0 0 (map_zero _)
  have h := Tail.bound hrp hline hG hgb (by
    filter_upwards [he,htend.eventually (tail_germ hn hR i ht)] with s he' hs'
    exact (congrArg Complex.ofReal hs'.symm).trans he') k
  rw [← coeff_difference hf.contDiffAt hp.contDiffAt,Wave.coeff,
    show (full hn hR t ∘ line x - OrbitFactor.finiteTrace hn hR i t ∘ line x) =
      ((full hn hR t - OrbitFactor.finiteTrace hn hR i t) ∘ line x) from rfl,
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (show ContDiffAt ℝ (k:ℕ) _ 0 from hline.contDiffAt) (Set.left_mem_Icc.mpr zero_le_one),
    norm_mul,Real.norm_of_nonneg (exp_pos _).le,Real.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left h (exp_pos _).le).trans_eq ?_
  rw [majorant,show -((gapHeight R i - b)*t) = b*t + -H*t by unfold H; ring,exp_add]
  ring

lemma late_jet (Z : Contours hn hR J) (i : ℕ) (L : Dual ℝ (↥(space n) → ℝ))
    (b : ℝ) (hb : b < gapHeight R i) :
    Tendsto (fun t => exp (b*t) *
      (L (jet n (full hn hR t)) - L (jet n (OrbitFactor.finiteTrace hn hR i t))))
      atTop (𝓝 0) := by
  let q (k : ℕ) (t : ℝ) := exp (b*t) •
    (part (full hn hR t) k - part (OrbitFactor.finiteTrace hn hR i t) k)
  have hs : Tendsto (fun t => ∑ k ∈ range (n+1), L (q k t)) atTop
      (𝓝 (∑ _ ∈ range (n+1), (0:ℝ))) := by
    apply tendsto_finsetSum
    intro k _
    have hg : ∀ t, q k t ∈ jets ↥(space n) k := by
      intro t
      apply Submodule.smul_mem
      exact Submodule.sub_mem _ (part_degree _ k) (part_degree _ k)
    have h := apply_limit (d := k) (f := q k) (g := 0) L hg (.const _ 0)
      (fun x => late Z i k x b hb)
    rwa [map_zero] at h
  simpa only [sum_const_zero,q,map_smul,map_sub,smul_eq_mul,← mul_sum,sum_sub_distrib,
    jet,map_sum] using hs

end Transfer
end Polygon
