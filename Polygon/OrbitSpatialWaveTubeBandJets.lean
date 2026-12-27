import Polygon.OrbitSpatialWaveTubeBandField
import Polygon.OrbitSpatialWaveTubeJets
import Polygon.OrbitSpatialWaveTubeFiltered

/-! # Filtered travelling packets have rapidly vanishing residuals -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b : ℝ} {C : Cutoff}

theorem bandSeed_spatial (hr : 0 < r) (hc : Away C) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m k : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R → ∀ t : ℝ, |t| ≤ T → ∀ p : Plane,
      b*h^angleExponent m ≤ dist p (center x ξ t) →
      ‖iteratedFDeriv ℝ k ((bandSeed hr hc g hh x ξ).field t) p‖ ≤ C*h^q := by
  obtain ⟨M,hM,hm⟩ := filtered_state hr (scaleBound R T) hc g m k hb q
  refine ⟨M,hM,?_⟩
  filter_upwards [scales hr] with h hs hh x ξ hξ t ht p hp
  let a : Frame r (scaleBound R T) := ⟨ξ,2*π*√h,-t*(2*π)^2,
    ⟨hξ.1,hξ.2.trans (le_max_left _ _)⟩,hs.2.2,by
      rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg (2*π))]
      exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans (le_max_right _ _)⟩
  have he : (bandSeed hr hc g hh x ξ).field t =
      Hexagon.Packet.phase (-t*‖ξ‖/h) • state (a.filtered hr hc g) h (center x ξ t) ξ :=
    funext (bandSeed_field hr hc a g hh t rfl rfl x)
  rw [he,iteratedFDeriv_const_smul_apply ((smooth_state _ _ _ _).contDiffAt.of_le
    (show (k:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)),norm_smul,norm_phase,one_mul]
  exact hm h ⟨hh,hs.2.1⟩ a _ _ hp

theorem bandSeed_tails (hr : 0 < r) (hc : Away C) (R : ℝ) (g : 𝓢(Plane,ℂ)) :
    SpatialTails r R (fun _ hh => bandSeed hr hc g hh) := by
  intro T m k b hb q
  exact bandSeed_spatial hr hc R T g m k hb q

theorem band_tube_jets (hr : 0 < r) (hc : Away C) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let w := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := bandSeed hr hc g hh x ξ
      ∀ t : ℝ, |t| ≤ T →
      TubeJet (w.position d) (w.velocity d) t (center x ξ t) (b*h^angleExponent m) (C*h^q) :=
  SpatialTails.jets (bandSeed_tails hr hc R g) hr T m hb q

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

