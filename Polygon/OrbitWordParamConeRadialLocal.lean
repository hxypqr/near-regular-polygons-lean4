import Polygon.OrbitWordParamConeRadialDistance
import Polygon.OrbitWordParamConeSlotLeg

/-! # Elimination of chord coordinates away from the tip time -/

noncomputable section
namespace Polygon.CornerRate.Sector.Radial
open Real MeasureTheory Filter Topology Set
open Angle.Sommerfeld
variable {ω r s a : ℝ}

open Metric

theorem localize (hr : 0 < r) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧
      ∀ x ∈ closedBall r d, ∀ y ∈ closedBall s d, ∀ q : ℝ, -1 ≤ q →
        chord x y q ∈ closedBall (r+s) d → |q-1| < ε := by
  let f := fun z : ℝ × ℝ × ℝ => (z.2.2^2-z.1^2-z.2.1^2)/(2*z.1*z.2.1)
  have he : f (r,s,r+s) = 1 := by unfold f; dsimp; field_simp; ring
  have hc : ContinuousAt f (r,s,r+s) := by
    unfold f
    refine ContinuousAt.div (by fun_prop) (by fun_prop) ?_
    dsimp
    positivity
  rw [ContinuousAt,he] at hc
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp
    (hc (ball_mem_nhds _ hε))
  let d := min b (min (r/2) (s/2))
  have hd : 0 < d := lt_min hb (lt_min (half_pos hr) (half_pos hs))
  have hd₁ : d ≤ b := min_le_left ..
  have h₁ : d ≤ r/2 := (min_le_right ..).trans (min_le_left ..)
  have h₂ : d ≤ s/2 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨d,hd,fun x hx y hy q hq hD => ?_⟩
  have hu : (x,y,chord x y q) ∈ closedBall (r,s,r+s) b := by
    rw [mem_closedBall,Prod.dist_eq,Prod.dist_eq,max_le_iff,max_le_iff]
    exact ⟨(mem_closedBall.mp hx).trans hd₁,(mem_closedBall.mp hy).trans hd₁,
      (mem_closedBall.mp hD).trans hd₁⟩
  have h := mem_ball.mp (hb' hu)
  have hx' : 0 < x := by
    rw [mem_closedBall,Real.dist_eq,abs_le] at hx
    linarith
  have hy' : 0 < y := by
    rw [mem_closedBall,Real.dist_eq,abs_le] at hy
    linarith
  have hq' : f (x,y,chord x y q) = q := by
    simp only [f,chord_sq hx' hy' hq]
    field_simp
    ring
  rwa [hq',Real.dist_eq] at h

open Transfer.NormalForm.Cone
theorem outside (hr : 0 < r) (hs : 0 < s) {ε : ℝ} (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ W : Slab, r+s-d < W.lo → W.hi < r+s+d →
      ∀ b : ℝ, 0 < b → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ x ∈ closedBall r d, ∀ y ∈ closedBall s d, ∀ q : ℝ, -1 ≤ q → ε ≤ |q-1| →
        ∀ h : ℝ, 0 < h → ∀ p : ℝ, b ≤ |p| → ∀ t : ℝ,
          ‖W.planar (chord x y q) h p t‖ ≤ C*h^k := by
  obtain ⟨d,hd,hc⟩ := localize hr hs hε
  refine ⟨d,hd,fun W hl hu b hb k => ?_⟩
  obtain ⟨C,hC,he⟩ := W.direct_rapid hl k
  refine ⟨C/b^k,by positivity,fun x hx y hy q hq hv h hh p hp t => ?_⟩
  have hD : chord x y q ∉ closedBall (r+s) d := fun hD => (hc x hx y hy q hq hD).not_ge hv
  rw [mem_closedBall,Real.dist_eq,not_le,lt_abs] at hD
  rcases hD with hD|hD
  · have hh' : W.hi ≤ chord x y q := by linarith
    have hz : W.planar (chord x y q) h p t = 0 :=
      Slab.action_later (W.test h p t) hh' (direct (chord x y q))
    rw [hz,norm_zero]
    positivity
  exact Transfer.NormalForm.Sectors.Beam.scale_rapid hb hh hp (norm_nonneg _) k
    (he _ ⟨chord_nonneg ..,by linarith⟩ h p t)

end Polygon.CornerRate.Sector.Radial
