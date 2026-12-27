import Polygon.OrbitSpatialWaveTubeCalculus
import Polygon.OrbitHexWaveSommerfeldMovingJets
import Polygon.OrbitHexWaveSommerfeldMovingRapid

/-! # Rapid spatial estimates for the actual frequency-localized free wave -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

open scoped InnerProductSpace
variable {r b : ℝ}

lemma smooth_state (g : 𝓢(Plane,ℂ)) (h : ℝ) (x ξ : Plane) :
    ContDiff ℝ ∞ (state g h x ξ) := by
  have hp : ContDiff ℝ ∞ (fun z => 2*π*⟪z,carrier h ξ⟫_ℝ) := by
    have hq : (fun z => ⟪z,carrier h ξ⟫_ℝ) = ⇑(innerSL ℝ (carrier h ξ)) :=
      funext fun z => real_inner_comm _ _
    exact contDiff_const.mul (show ContDiff ℝ ∞ (fun z => ⟪z,carrier h ξ⟫_ℝ)
      by rw [hq]; exact (innerSL ℝ (carrier h ξ)).contDiff)
  exact ((phase_smooth.comp hp).mul contDiff_const).mul
    ((g.smooth ⊤).comp (by fun_prop : ContDiff ℝ ∞ (fun z : Plane => (√h)⁻¹ • (z-x))))

theorem seed_spatial (hr : 0 < r) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m k : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R → ∀ t : ℝ, |t| ≤ T → ∀ p : Plane,
      b*h^angleExponent m ≤ dist p (center x ξ t) →
      ‖iteratedFDeriv ℝ k ((seed hr g hh x ξ).field t) p‖ ≤ C*h^q := by
  obtain ⟨C,hC,hc⟩ := state_jet_tail hr (scaleBound R T) g m k hb q
  refine ⟨C,hC,?_⟩
  filter_upwards [scales hr] with h hs hh x ξ hξ t ht p hp
  let a : Frame r (scaleBound R T) := ⟨ξ,2*π*√h,-t*(2*π)^2,
    ⟨hξ.1,hξ.2.trans (le_max_left _ _)⟩,hs.2.2,by
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (2*π))]
      exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_max_right _ _)⟩
  have he : (seed hr g hh x ξ).field t =
      Hexagon.Packet.phase (-t*‖ξ‖/h) • state (a.envelope hr g) h (center x ξ t) ξ :=
    funext (seed_field hr a g hh t rfl rfl x)
  rw [he,iteratedFDeriv_const_smul_apply ((smooth_state _ _ _ _).contDiffAt.of_le
    (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)),norm_smul,norm_phase,one_mul]
  exact (hc h ⟨hh,hs.2.1⟩ a _ _ hp).trans
    (mul_le_of_le_one_right (by positivity) (weight_le_one _))

lemma tube_scales (m : ℕ) (hb : 0 < b) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ b*h^angleExponent m ∧ b*h^angleExponent m ≤ 1 := by
  have hr : 0 < angleExponent m := by
    unfold angleExponent
    rw [sub_pos,div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith [(Nat.cast_nonneg (α:=ℝ) m)]
  have hl : 0 < 1-angleExponent m := by
    have := reserve_pos m
    unfold reserve at this
    linarith
  have ht (s : ℝ) (hs : 0 < s) :
      Tendsto (fun h : ℝ => h^s) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hs.ne'] using
      ((Real.continuous_rpow_const (q:=s) hs.le).continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto
  filter_upwards [(ht _ hl).eventually (eventually_lt_nhds hb),
    (ht _ hr).eventually (eventually_lt_nhds (show 0 < 1/b by positivity)),
    self_mem_nhdsWithin] with h hh hu hp
  change 0 < h at hp
  constructor
  · have he := mul_le_mul_of_nonneg_right hh.le (rpow_nonneg hp.le (angleExponent m))
    rw [←Real.rpow_add hp,sub_add_cancel,Real.rpow_one] at he
    exact he
  rw [mul_comm]
  exact ((lt_div_iff₀ hb).mp hu).le

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

