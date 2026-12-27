import Polygon.OrbitHexWaveConeAverage

/-! Analytic extension of the actual shifted front in the travel time.
Both radii and the cone angle are retained without rescaling. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology Set Transfer

def offset (r s t : ℝ) := ((r+s+t)^2-(r+s)^2)/(2*r*s)

def after (n : ℕ) (ψ r s t : ℝ) := coefficient n ψ r s (offset r s t)

theorem after_extension {n : ℕ} {ψ r s : ℝ}
    (h : cos (π^2/wedge n) ≠ cos (π*ψ/wedge n)) (hr : 0 < r) (hs : 0 < s) :
    ∃ f : ℝ → ℝ, AnalyticAt ℝ f 0 ∧ ∀ᶠ t in 𝓝 (0:ℝ), 0 ≤ t → f t = after n ψ r s t := by
  obtain ⟨F,hF,hE⟩ := angular_average (wedge n/π) h
  have hz : offset r s 0 = 0 := by simp [offset]
  have ha : AnalyticAt ℝ (offset r s) 0 :=
    (((analyticAt_const.add analyticAt_id).pow 2).sub analyticAt_const).div_const
  have hu : AnalyticAt ℝ F (offset r s 0) := by rwa [hz]
  refine ⟨fun t => -(F (offset r s t)) / (4*π^2*(wedge n/π) * √(2*r*s)),
    (hu.comp (f:=offset r s) ha).neg.div_const,?_⟩
  have hu' : Tendsto (offset r s) (𝓝 0) (𝓝 0) := by simpa [hz] using ha.continuousAt.tendsto
  filter_upwards [hu'.eventually hE] with t ht ht'
  have ho : 0 ≤ offset r s t := by
    refine div_nonneg (sub_nonneg.mpr ?_) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right ht') _
  rw [ht ho]
  rfl

theorem front_interval {n : ℕ} {ψ r s : ℝ}
    (h : cos (π^2/wedge n) ≠ cos (π*ψ/wedge n)) (hr : 0 < r) (hs : 0 < s) :
    ∃ d : ℝ, 0 < d ∧ ∃ f : ℝ → ℂ, ∀ t ∈ Icc 0 d,
      AnalyticAt ℝ f t ∧ f t = ↑(after n ψ r s t) := by
  obtain ⟨F,hF,hE⟩ := after_extension h hr hs
  obtain ⟨d,hd,hD⟩ := Metric.mem_nhds_iff.mp (hF.eventually_analyticAt.and hE)
  refine ⟨d/2,half_pos hd,Complex.ofRealCLM ∘ F,fun t ht => ?_⟩
  have hu : t ∈ Metric.ball 0 d := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_of_nonneg ht.1]
    exact ht.2.trans_lt (half_lt_self hd)
  obtain ⟨ha,he⟩ := hD hu
  exact ⟨(Complex.ofRealCLM.analyticAt (F t)).comp (f:=F) ha,
    congrArg Complex.ofReal (he ht.1)⟩

end Polygon.Hexagon.Packet.Front
