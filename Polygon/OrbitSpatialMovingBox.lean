import Polygon.OrbitSpatialUniformSheets
import Polygon.OrbitWordParamConeMovingOff

/-! # Simultaneous space and time neighborhoods in the moving physical frame -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Set Filter Topology CornerRate.Sector Tail.Fan OrbitMark Sectors
variable {n : ℕ} [NeZero n] {x y : Plane} {T : ℝ}

def readings (i : Fin n) (x y : Plane) (z : space n) (e : Bool) :=
  physicalRays (Tail.Fan.delta z i) (centerFrame z i x) (centerFrame z i y) e

theorem moving_frame (hn : 3 ≤ n) (i : Fin n)
    {U : Bool → Set Rays}
    (hi : ∀ᶠ z : Pair in 𝓝 (Tail.Fan.delta (0:space n) i,centerFrame 0 i x,centerFrame 0 i y),
      ∀ e, physicalRays z.1 z.2.1 z.2.2 e ∈ U e) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ z in 𝓝 (0 : space n),
      ∀ x' ∈ Metric.closedBall x d, ∀ y' ∈ Metric.closedBall y d, ∀ e,
        readings i x' y' z e ∈ U e := by
  obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp hi
  have hp := half_pos (half_pos hd)
  refine ⟨d/2/2,hp,?_⟩
  filter_upwards [(delta_continuous hn i).tendsto (Metric.closedBall_mem_nhds _ (half_pos hd)),
    (center_continuous hn i x).tendsto (Metric.closedBall_mem_nhds _ hp),
    (center_continuous hn i y).tendsto (Metric.closedBall_mem_nhds _ hp)]
    with z hδ hx₀ hy₀ x' hx' y' hy'
  apply hh (a:=(Tail.Fan.delta z i,centerFrame z i x',centerFrame z i y'))
  rw [Metric.mem_ball,Prod.dist_eq,Prod.dist_eq]
  refine (max_le (Metric.mem_closedBall.mp hδ) (max_le ?_ ?_)).trans_lt (half_lt_self hd)
  · refine (dist_triangle _ (centerFrame z i x) _).trans ?_
    rw [center_dist]
    exact (add_le_add (Metric.mem_closedBall.mp hx') (Metric.mem_closedBall.mp hx₀)).trans_eq
      (add_halves (d/2))
  · refine (dist_triangle _ (centerFrame z i y) _).trans ?_
    rw [center_dist]
    exact (add_le_add (Metric.mem_closedBall.mp hy') (Metric.mem_closedBall.mp hy₀)).trans_eq
      (add_halves (d/2))

theorem moving_pair (hn : 3 ≤ n) (i : Fin n)
    (hx : centerFrame 0 i x ≠ 0) (hy : centerFrame 0 i y ≠ 0)
    {U : Bool → Set Rays} (hU : ∀ e, U e ∈ 𝓝 (readings i x y 0 e)) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ z in 𝓝 (0 : space n),
      ∀ x' ∈ Metric.closedBall x d, ∀ y' ∈ Metric.closedBall y d, ∀ e,
        readings i x' y' z e ∈ U e := by
  exact moving_frame hn i (eventually_all.mpr fun e => (rays_cont e hx hy _).tendsto (hU e))

def RegularMiss (i : Fin n) (x y : Plane) (T : ℝ) :=
  centerFrame 0 i x ≠ 0 ∧ centerFrame 0 i y ≠ 0 ∧
    (∀ e, Legal (readings i x y 0 e).1) ∧ ∀ e, Avoids (readings i x y 0 e) T

theorem RegularMiss.box (hn : 3 ≤ n) {i : Fin n} (H : RegularMiss i x y T) :
    ∃ ρ d : ℝ, 0 < ρ ∧ 0 < d ∧ ∃ U : Bool → Set Rays,
      (∀ W : Slab, T-ρ < W.lo → W.hi < T+ρ → W.Rapid U) ∧
      ∀ᶠ z in 𝓝 (0 : space n),
      ∀ x' ∈ Metric.closedBall x d, ∀ y' ∈ Metric.closedBall y d, ∀ e,
        readings i x' y' z e ∈ U e := by
  obtain ⟨hx,hy,hL,hA⟩ := H
  obtain ⟨ρ,hρ,U,hU,he⟩ := uniform_sheets hL (fun _ => norm_pos_iff.mpr hx)
    (fun _ => norm_pos_iff.mpr hy) hA
  obtain ⟨d,hd,hh⟩ := moving_pair hn i hx hy hU
  exact ⟨ρ,d,hρ,hd,U,he,hh⟩

end Polygon.Transfer.NormalForm.Cone.Slab
