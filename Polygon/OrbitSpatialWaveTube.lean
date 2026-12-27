import Polygon.OrbitSpatialWaveTubeAlpha
import Polygon.OrbitSpatialWaveTubeRepresentatives

/-! # The compact taper travelling at the free group velocity -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap


variable {r : ℝ}

lemma taper_zero_out (x ξ p : Plane) (t : ℝ) (hr : 0 < r)
    (hp : r ≤ dist p (center x ξ t)) :
    let v := r⁻¹ • (-velocity ξ)
    let y := scaledPoint x ξ r t p
    taper y = 0 ∧ spatial v taper y = 0 ∧ spatial v (spatial v taper) y = 0 := by
  have hy : 1/2 < ‖scaledPoint x ξ r t p‖ := by
    rw [scaledPoint_norm hr]
    exact lt_of_lt_of_le (by norm_num) ((one_le_div hr).mpr hp)
  obtain ⟨ha,hb,hc⟩ := taper_out hy
  dsimp only
  rw [spatial_second taper_smooth,ha,hc,spatial,hb]
  simp

def tube (x ξ : Plane) (r : ℝ) (hr : 0 < r) : Windowed := by
  let v := r⁻¹ • (-velocity ξ)
  let y := scaledPoint x ξ r
  have hd := spatial_smooth taper_smooth v
  exact {
    a := fun t p => taper (y t p)
    b := fun t p => spatial v taper (y t p)
    c := fun t p => spatial v (spatial v taper) (y t p)
    ha := taper_smooth.continuous.comp (scaledPoint_joint x ξ r)
    hb := hd.continuous.comp (scaledPoint_joint x ξ r)
    hc := (spatial_smooth hd v).continuous.comp (scaledPoint_joint x ξ r)
    da := fun t p => ((taper_smooth.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
      t (scaledPoint_time x ξ p r t)
    db := fun t p => ((hd.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt
      t (scaledPoint_time x ξ p r t)
    local_support := by
      intro t
      refine ⟨_,isCompact_closedBall (center x ξ t) (r+1),?_⟩
      intro s hs p hp
      refine taper_zero_out x ξ p s hr ?_
      have hd' := (drift_dist x ξ s t).trans
        (show |s-t| ≤ 1 from abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩)
      rw [mem_closedBall,not_le] at hp
      linarith [dist_triangle p (center x ξ s) (center x ξ t)]
  }

lemma tube_zero_out (x ξ : Plane) (hr : 0 < r) (t : ℝ) {p : Plane}
    (hp : p ∉ ball (center x ξ t) r) :
    (tube x ξ r hr).a t p = 0 ∧ (tube x ξ r hr).b t p = 0 ∧ (tube x ξ r hr).c t p = 0 :=
  taper_zero_out x ξ p t hr (not_lt.mp (mt mem_ball.mpr hp))

lemma tube_smooth (x ξ : Plane) (hr : 0 < r) (t : ℝ) :
    ContDiff ℝ ∞ ((tube x ξ r hr).a t) := by
  have hh : ContDiff ℝ ∞ (scaledPoint x ξ r t) := by unfold scaledPoint; fun_prop
  exact taper_smooth.comp hh

lemma tube_compact (x ξ : Plane) (hr : 0 < r) (t : ℝ) :
    HasCompactSupport ((tube x ξ r hr).a t) :=
  HasCompactSupport.intro (isCompact_closedBall (center x ξ t) r)
    (fun _ h => (tube_zero_out x ξ hr t (fun hh => h (ball_subset_closedBall hh))).1)

lemma tube_inner (x ξ : Plane) (hr : 0 < r) (t : ℝ) {p : Plane}
    (hp : dist p (center x ξ t) < r/4) :
    (tube x ξ r hr).a t p = 1 ∧ (tube x ξ r hr).b t p = 0 ∧ (tube x ξ r hr).c t p = 0 := by
  have hh : ‖scaledPoint x ξ r t p‖ < 1/4 := by
    rw [scaledPoint_norm hr,div_lt_iff₀ hr]
    linarith
  obtain ⟨ha,hb,hc⟩ := taper_central hh
  simp only [tube,spatial_second taper_smooth,ha,hc]
  simp [spatial,hb]

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

