import Polygon.OrbitSpatialWaveTubeSource
import Polygon.OrbitSpatialWaveTubeCost
import Polygon.OrbitSpatialWaveTubeVelocity

/-! # Uniform residual bounds for a free wave in a moving disk -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b R : ℝ} {F : ∀ h : ℝ, 0 < h → Plane → Plane → Data}

theorem SpatialTails.jets (H : SpatialTails r R F) (hr : 0 < r) (T : ℝ)
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let w := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := F h hh x ξ
      ∀ t : ℝ, |t| ≤ T →
      TubeJet (w.position d) (w.velocity d) t (center x ξ t) (b*h^angleExponent m) (C*h^q) := by
  obtain ⟨A,hA,ha⟩ := tube_cost
  obtain ⟨D,hD,hd⟩ := H.decay hr T m (show 0 < b/4 by positivity) (q+2)
  refine ⟨4*A*D*√π,by positivity,?_⟩
  filter_upwards [hd,tube_scales m hb] with h he hs hh x ξ hξ w d t ht
  let l := b*h^angleExponent m
  have hl : 0 < l := by unfold l; positivity
  have hu : l ≤ 1 := hs.2
  rw [show 4*A*D*√π*h^q = (4*A*D*h^q)*√π by ring]
  refine Windowed.jet_of_source w d (tube_smooth _ _ _ _) (tube_compact _ _ _ _)
    (fun p hp => ⟨(tube_zero_out x ξ hl t hp).1,(tube_zero_out x ξ hl t hp).2.1⟩)
    (by positivity) ?_ ?_
  · intro p
    by_cases hp : dist p (center x ξ t) < l/4
    · rw [show w.source d t p = 0 from tube_source_inner d hl hp,norm_zero]
      positivity
    have hv := he hh x ξ hξ t ht p (by unfold l at hp; linarith)
    have hz := (ha x ξ hl hu t p).source_le d
    have hh' : A/l^2 ≤ A/h^2 :=
      div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ hh.le hs.1 2)
    refine hz.trans ((mul_le_mul (mul_le_mul_of_nonneg_left hh' (by norm_num : (0:ℝ) ≤ 4))
      hv (by positivity) (by positivity)).trans_eq ?_)
    rw [Real.rpow_add hh,Real.rpow_two]
    field_simp
  intro p hp
  exact tube_source_outer d hl (lt_of_le_of_lt hu (not_le.mp (mt mem_closedBall.mpr hp)))
theorem tube_jets (hr : 0 < r) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let w := tube x ξ (b*h^angleExponent m) (by positivity)
      let d := seed hr g hh x ξ
      ∀ t : ℝ, |t| ≤ T →
      TubeJet (w.position d) (w.velocity d) t (center x ξ t) (b*h^angleExponent m) (C*h^q) :=
  (seed_tails hr R g).jets hr T m hb q

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

