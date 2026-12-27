import Polygon.OrbitHexWaveSommerfeldMovingLoss

/-! Uniform L² propagation of packets under the planar half-wave. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {v u ξ η : Plane} {r R s t h : ℝ}


/-- Removing all frequencies whose physical momentum differs from the
carrier by more than r/8 changes the propagated state by any power of h. -/
theorem cutoff_loss (hr : 0 < r) (g : 𝓢(Plane, ℂ)) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1 → ∀ T : ℝ, ∀ x ξ : Plane,
      let v := wave T (packet g hh x ξ)
      ‖v-localized hr h ξ v‖ ≤ C*h^q := by
  obtain ⟨k,_,hk⟩ := sufficient_order (by norm_num : (0:ℝ) < 1/2) 0 q
  rw [add_zero] at hk
  let M := ∫ η, moment (𝓕 g) k η
  have hM : 0 ≤ M := integral_nonneg fun η => sq_nonneg _
  let C := 2*(8*(2*π)/r)^k * √M
  have hC : 0 ≤ C := by unfold C; positivity
  refine ⟨C,hC,fun h hh hu T x ξ => ?_⟩
  let v := wave T (packet g hh x ξ)
  have ht : ‖v-localized hr h ξ v‖ ≤ 2*(8*(2*π*√h)/r)^k * √M := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hM]
    exact loss_moment hr hh x ξ T g k
  refine ht.trans ?_
  rw [show 8*(2*π*√h)/r = 8*(2*π)/r*√h by ring,mul_pow,
    Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hh.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hh hu hk) hC)
  unfold C
  exact le_of_eq (by ring)

lemma scales (hr : 0 < r) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < h ∧ h ≤ 1 ∧ 2*π*√h ∈ Ioo (0:ℝ) (r/4) := by
  have hl : Tendsto (fun h : ℝ => 2*π*√h) (𝓝[>] 0) (𝓝 0) := by
    simpa using! (continuous_const.mul Real.continuous_sqrt :
      Continuous (fun h : ℝ => 2*π*√h)).continuousWithinAt
      (s:=Ioi (0:ℝ)) (x:=0) |>.tendsto
  filter_upwards [self_mem_nhdsWithin, eventually_nhdsWithin_of_eventually_nhds
    (gt_mem_nhds zero_lt_one),hl.eventually (gt_mem_nhds (by positivity : 0 < r/4))]
    with h hh hu hs
  change 0 < h at hh
  exact ⟨hh,le_of_lt hu,by positivity,hs⟩

def scaleBound (R T : ℝ) := max R (T*(2*π)^2)

theorem travel (hr : 0 < r) (R T : ℝ) (g : 𝓢(Plane, ℂ)) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ T → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      ∃ a : Frame r (scaleBound R T), a.ξ = ξ ∧ a.s = 2*π*√h ∧ a.t = -t*(2*π)^2 ∧
        ‖wave t (packet g hh x ξ) -
          phase (-t*‖ξ‖/h) • packet (a.envelope hr g) hh (center x ξ t) ξ‖ ≤ C*h^q := by
  obtain ⟨C,hC,hc⟩ := cutoff_loss hr g q
  refine ⟨C,hC,?_⟩
  filter_upwards [scales hr] with h hs hh t ht x ξ hξ
  let a : Frame r (scaleBound R T) := ⟨ξ,2*π*√h,-t*(2*π)^2,
    ⟨hξ.1,hξ.2.trans (le_max_left _ _)⟩,hs.2.2,by
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (2*π))]
      exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_max_right _ _)⟩
  refine ⟨a,rfl,rfl,rfl,?_⟩
  have he := hc h hh hs.2.1 t x a.ξ
  dsimp only at he
  rw [localized_wave hr a g hh t rfl rfl] at he
  exact he

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

