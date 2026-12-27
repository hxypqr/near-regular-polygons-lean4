import Polygon.OrbitTriangleConnection
import Polygon.OrbitSectorTheorem
import Polygon.SharpPaths

/-! # Full exponential rate on marked lines at every Taylor order

The cutoff is chosen between the requested rate's square root and the
regular polygon threshold. Identifying the geometric constant on the
whole real segment lets us use the residual estimates without a bound
on the order of the Taylor coefficient. -/

noncomputable section
namespace Polygon.Tail
open Filter Topology Set Real OrbitMark OrbitFactor CornerRate Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

variable {n : ℕ} [NeZero n] {R : Body}

/-- The unnormalized heat trace after removing its area, perimeter and angle terms. -/
def heatRemainder (hn : 3 ≤ n) (hR : Regular n R) (t : ℝ) (x : space n) :=
  CornerRate.twoTerms (body hn hR x) t - Fan.angleCoeff x

theorem heatRemainder_analytic (hn : 3 ≤ n) (hR : Regular n R) {t : ℝ} (ht : 0 < t) :
    AnalyticAt ℝ (heatRemainder hn hR t) 0 := by
  have hh := (Sharp.heat_observable hn hR ht).1
  have ha := (OrbitFactor.Low.area_analytic hn hR).div_const (c := 4*π*t)
  have hp := (Fan.perimeter_analytic hn hR).div_const (c := 8*√(π*t))
  exact ((hh.sub ha).add hp).sub (Fan.angle_analytic hn)

/-- For a given rate, the same neighborhood works at every order. -/
theorem line_rates (hn : 3 ≤ n) (hR : Regular n R) {c : ℝ} (hc : 0 < c)
    (hcut : c < (regularCut n)^2) :
    ∀ᶠ x in 𝓝 (0:space n), ∀ k : ℕ,
      Tendsto (fun t => Wave.coeff (fun s : ℝ => heatRemainder hn hR t (s • x)) k /
        ShapeRate.damp c t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hpos : 0 < regularCut n := (by norm_num : (0:ℝ) < 11/20).trans (regular_margin hn)
  obtain ⟨a,ha,hac⟩ := exists_between ((Real.sqrt_lt' hpos).mpr hcut)
  have ha₀ := (Real.sqrt_pos.mpr hc).trans ha
  have hca : c < a^2 := (Real.sqrt_lt' ha₀).mp ha
  obtain ⟨d,hcd,hda⟩ := exists_between hca
  let B := Construction.standardMotion Kernel.heat_diagonal
  have hs := (arc_sides hn hR B (Construction.standardProjection Kernel.heat_diagonal)
    hac).mp (arc_straight hn hR B ha₀)
  filter_upwards [hs,short_segments ((Fan.normal_data hn hR).and
    (Fan.angle_identify hn Sector.classical_polygon))] with x hx hg k
  obtain ⟨T⟩ := hx
  let M := T.sides.model
  have hf := M.arc ha₀ (B.upper_bound ha₀) B.bounded (hc.trans hcd) hda T.derivatives
  have he (t : ℝ) : EqOn (M.residual t)
      (fun s : ℝ => heatRemainder hn hR t (s • x)) (Icc 0 1) := by
    intro s h
    obtain ⟨hp,hq⟩ := hg s h
    have hM := (M.identify_corner B ha₀ h hp.twoTerms_limit).trans hq
    exact congrArg (fun z => twoTerms (path hn hR x s) t - z) hM
  apply (hf.rate hcd k).congr'
  filter_upwards with t
  rw [Wave.coeff,Wave.coeff,iteratedDerivWithin_congr (n:=k) (he t)
    (left_mem_Icc.mpr zero_le_one)]

theorem line_rate (hn : 3 ≤ n) (hR : Regular n R) {c : ℝ} (hc : 0 < c)
    (hcut : c < (regularCut n)^2) (k : ℕ) :
    ∀ᶠ x in 𝓝 (0:space n),
      Tendsto (fun t => Wave.coeff (fun s : ℝ => heatRemainder hn hR t (s • x)) k /
        ShapeRate.damp c t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
  (line_rates hn hR hc hcut).mono (fun _ hx => hx k)

/-- Scaling a direction only multiplies its k-th Taylor coefficient by
the k-th power of the scale, so no smallness of x is needed. -/
theorem line_rate_all (hn : 3 ≤ n) (hR : Regular n R) {c : ℝ} (hc : 0 < c)
    (hcut : c < (regularCut n)^2) (k : ℕ) (x : space n) :
    Tendsto (fun t => Wave.coeff (fun s : ℝ => heatRemainder hn hR t (s • x)) k /
      ShapeRate.damp c t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun r : ℝ => r • x) by fun_prop).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  obtain ⟨r,hr,h⟩ := ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (ht.eventually (line_rate hn hR hc hcut k))).exists
  have h' := h.div_const (r^k)
  rw [zero_div] at h'
  apply h'.congr'
  filter_upwards [self_mem_nhdsWithin] with t (hp : 0 < t)
  have hs : ContDiffAt ℝ (k:ℕ) (heatRemainder hn hR t) 0 :=
    (heatRemainder_analytic hn hR hp).contDiffAt
  have he (z : space n) :
      Wave.coeff (fun s : ℝ => heatRemainder hn hR t (s • z)) k =
        Wave.part (heatRemainder hn hR t) k z := Wave.coeff_line hs z
  rw [he,he,Wave.part_smul,mul_div_assoc,mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne')]

end Polygon.Tail
