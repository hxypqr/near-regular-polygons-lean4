import Polygon.OrbitSpatialScreen

/-! # Spatial exclusion tests for unequal propagation times -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

open Metric

def TimedFlights (e : Fin (n+1) → Fin N) (T : Fin (n+1) → ℝ)
    (x : Fin (n+1) → Plane) :=
  ∀ i, Flight (e i) (x (previous i)) (x i) (T i)

def TimedExclude (e : Fin (n+1) → Fin N) (T : Fin (n+1) → ℝ) (ε : ℝ)
    (x : Fin (n+1) → Plane) :=
  ∃ i, ∃ U : Bool → Set Cone.Rays,
    (∀ W : Slab, T i-ε < W.lo → W.hi < T i+ε → W.Rapid U) ∧
     ∀ᶠ z in 𝓝 (0 : space N), ∀ a ∈ closedBall (x (previous i)) ε,
       ∀ b ∈ closedBall (x i) ε, ∀ d, Slab.readings (e i) a b z d ∈ U d

theorem failed_flight {e : Fin (n+1) → Fin N} {T : Fin (n+1) → ℝ}
    {x : Fin (n+1) → Plane} (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (hx : ∀ i, x i ∈ K.pts) (hc : ¬ TimedFlights e T x) :
    ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), TimedExclude e T w.1 w.2 := by
  unfold TimedFlights at hc
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  obtain ⟨ρ,hρ,U,he,hu⟩ := flight_screen h₅ G _ (hx _) (hx _) hi
  obtain ⟨d,hd,h⟩ := Slab.moving_frame (by omega) (e i)
    (x:=x (previous i)) (y:=x i) he
  have ht : ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), w.1 + dist w.2 x < d :=
    (continuous_fst.add (continuous_snd.dist continuous_const)).continuousAt.eventually
      (gt_mem_nhds (by simpa using hd))
  filter_upwards [ht,continuous_fst.continuousAt.eventually (gt_mem_nhds hρ)] with w hw he
  refine ⟨i,U,fun W hl hr => hu W (by linarith) (by linarith),?_⟩
  have hs (k) : closedBall (w.2 k) w.1 ⊆ closedBall (x k) d := by
    intro y hy
    apply mem_closedBall.mpr
    exact (dist_triangle y (w.2 k) _).trans
      ((add_le_add (mem_closedBall.mp hy) (dist_le_pi_dist w.2 x k)).trans hw.le)
  filter_upwards [h] with z hz a ha b hb using hz _ (hs _ ha) _ (hs _ hb)
end Polygon.Transfer.NormalForm.Sectors
