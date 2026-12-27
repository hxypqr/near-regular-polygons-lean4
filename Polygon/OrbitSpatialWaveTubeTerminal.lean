import Polygon.OrbitSpatialWaveTubeClip
import Polygon.OrbitSpatialWaveTubeBandField

/-! # The filtered travelling tube at the terminal time -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b : ℝ} {C : Cutoff}

theorem band_tube_position (hr : 0 < r) (hc : Away C) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ t : ℝ, |t| ≤ T → ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let w := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := bandSeed hr hc g hh x ξ
      ∃ a : Frame r (scaleBound R T), a.ξ = ξ ∧ a.s = 2*π*√h ∧ a.t = -t*(2*π)^2 ∧
        ‖w.position d t - Hexagon.Packet.phase (-t*‖ξ‖/h) •
          packet (a.filtered hr hc g) hh (center x ξ t) ξ‖ ≤ C*h^q := by
  obtain ⟨B,hB,hb'⟩ := filtered_truncate hr (scaleBound R T) hc g m (show 0 < b/4 by positivity) q
  refine ⟨B,hB,?_⟩
  filter_upwards [scales hr] with h hs hh t ht x ξ hξ w d
  let a : Frame r (scaleBound R T) := ⟨ξ,2*π*√h,-t*(2*π)^2,
    ⟨hξ.1,hξ.2.trans (le_max_left _ _)⟩,hs.2.2,by
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (2*π))]
      exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_max_right _ _)⟩
  refine ⟨a,rfl,rfl,rfl,?_⟩
  let ρ := b*h^angleExponent m
  have hρ : 0 < ρ := by unfold ρ; positivity
  let F := tubeMask x ξ hρ t
  let G := packet (a.filtered hr hc g) hh (center x ξ t) ξ
  let c := Hexagon.Packet.phase (-t*‖ξ‖/h)
  have hf (z : Plane) (hz : dist z (center x ξ t) < b/4*h^angleExponent m) : F.f z = 1 :=
    (tube_inner x ξ hρ t (by unfold ρ; linarith)).1
  have hw := hb' h hh hs.2.1 a (IsometryEquiv.refl Plane) _ ξ F hf
  rw [rotate_self] at hw
  have hpos : w.position d t = c • F.clip G := by
    apply Lp.ext
    filter_upwards [w.position_ae d t,Lp.coeFn_smul c (F.clip G),
      F.clip_ae G,packet_ae (a.filtered hr hc g) hh (center x ξ t) ξ] with p hp hs' hf' hg
    have hseed := bandSeed_field hr hc a g hh t rfl rfl x p
    change d.field t p = c * _ at hseed
    change G p = _ at hg
    rw [hp,Windowed.pos,hseed,hs',Pi.smul_apply,hf',hg,smul_eq_mul]
    exact mul_left_comm _ _ _
  rw [hpos,←smul_sub,norm_smul,show ‖c‖ = 1 from norm_phase _,one_mul,norm_sub_rev]
  exact hw


end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

