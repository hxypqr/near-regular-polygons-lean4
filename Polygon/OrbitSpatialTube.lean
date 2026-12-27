import Polygon.OrbitSpatialFine

/-! # Localizing entire propagation polygons in one chart at a time

A cover may depend on all the positions in a cyclic word. The mask
centres are in the reference polygon, but their supports are allowed
to extend past its boundary. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Metric
variable {N : ℕ} [NeZero N] {R : Body} {C D : Cutoff}
    {A : Layout N} {ρ ε : ℝ} {W : Slab}

variable {a : Type} [Fintype a]

def Walk (next : a → a) (t : ℝ) (x : a → Plane) :=
  ∀ i, dist (x (next i)) (x i) ≤ t

theorem compact_walks (K : Body) (next : a → a) (t : ℝ) {ι : Type}
    (U : ι → Set (a → Plane)) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x : a → Plane, (∀ i, x i ∈ K.pts) → Walk next t x → ∃ j, x ∈ U j) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : a → Plane, (∀ i, x i ∈ K.pts) →
      Walk next (t + 2*ε) x → ∃ j, closedBall x ε ⊆ U j := by
  have hk : IsCompact {x : a → Plane | ∀ i, x i ∈ K.pts} := by
    simpa [Set.pi,Set.setOf_forall] using
      (isCompact_pi_infinite (s:=fun _ : a => K.pts) (fun _ => K.compact))
  apply hk.eventually_forall_of_forall_eventually
  intro x hx
  by_cases hw : Walk next t x
  · obtain ⟨j,hj⟩ := hc x hx hw
    obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp ((ho j).mem_nhds hj)
    have ht : ∀ᶠ w : ℝ × (a → Plane) in 𝓝 (0,x), w.1 + dist w.2 x < r :=
      (continuous_fst.add (continuous_snd.dist continuous_const)).continuousAt.eventually
        (gt_mem_nhds (by simpa using hr))
    filter_upwards [ht] with w hw _
    refine ⟨j,fun y hy => he (Metric.mem_ball.mpr ?_)⟩
    exact (dist_triangle y w.2 x).trans_lt
      ((add_le_add_left (Metric.mem_closedBall.mp hy) _).trans_lt hw)
  · unfold Walk at hw
    push Not at hw
    obtain ⟨i,hi⟩ := hw
    have ht : ∀ᶠ w : ℝ × (a → Plane) in 𝓝 (0,x),
        t + 2*w.1 < dist (w.2 (next i)) (w.2 i) :=
      (show Continuous (fun w : ℝ × (a → Plane) => t + 2*w.1) by fun_prop).continuousAt.eventually_lt
        (show Continuous (fun w : ℝ × (a → Plane) => dist (w.2 (next i)) (w.2 i))
          by fun_prop).continuousAt (by simpa using hi)
    filter_upwards [ht] with w hw he using (not_le.mpr hw (he i)).elim

end Polygon.Transfer.NormalForm.Sectors
