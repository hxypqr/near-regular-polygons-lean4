import Polygon.OrbitSpatialTimed

/-! # Localization with the same positive radius for both propagation durations -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

open Metric

def outerRegion (N : ℕ) [NeZero N] (K : Body) (r : ℝ) : Set Plane :=
  {x | x ∈ K.pts ∧ ∀ i : Fin N, r/2 ≤ dist x (tip i)}

theorem outer_compact (N : ℕ) [NeZero N] (K : Body) (r : ℝ) :
    IsCompact (outerRegion N K r) := by
  apply K.compact.inter_right
  change IsClosed {x : Plane | ∀ i : Fin N, r/2 ≤ dist x (tip i)}
  simp only [setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem timed_cover (h₅ : 5 ≤ N) (G : Tail.Fan.NormalData K (0:space N))
    (r : ℝ) (T : Fin (n+1) → ℝ) {ι : Type}
    (U : (Fin (n+1) → Fin N) → ι → Set (Fin (n+1) → Plane))
    (ho : ∀ e i, IsOpen (U e i))
    (hc : ∀ e x, (∀ i, x i ∈ outerRegion N K r) → TimedFlights e T x →
      ∃ j, x ∈ U e j) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : Fin (n+1) → Plane, (∀ i, x i ∈ outerRegion N K r) →
      ∀ e, (∃ j, closedBall x ε ⊆ U e j) ∨ TimedExclude e T ε x := by
  have hk : IsCompact {x : Fin (n+1) → Plane | ∀ i, x i ∈ outerRegion N K r} := by
    simpa [Set.pi,Set.setOf_forall] using
      (isCompact_pi_infinite (s:=fun _ : Fin (n+1) => outerRegion N K r)
        (fun _ => outer_compact N K r))
  apply hk.eventually_forall_of_forall_eventually
  intro x hx
  have he (e : Fin (n+1) → Fin N) : ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x),
      (∃ j, closedBall w.2 w.1 ⊆ U e j) ∨ TimedExclude e T w.1 w.2 := by
    by_cases hh : TimedFlights e T x
    · obtain ⟨j,hj⟩ := hc e x hx hh
      obtain ⟨r,hr,hj'⟩ := Metric.mem_nhds_iff.mp ((ho e j).mem_nhds hj)
      have ht : ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), w.1 + dist w.2 x < r :=
        (continuous_fst.add (continuous_snd.dist continuous_const)).continuousAt.eventually
          (gt_mem_nhds (by simpa using hr))
      filter_upwards [ht] with w hw
      refine Or.inl ⟨j,fun y hy => hj' (Metric.mem_ball.mpr ?_)⟩
      exact (dist_triangle y w.2 x).trans_lt
        ((add_le_add_left (Metric.mem_closedBall.mp hy) _).trans_lt hw)
    filter_upwards [failed_flight h₅ G (fun i => (hx i).1) hh] with w hw using Or.inr hw
  filter_upwards [eventually_all.mpr he] with w hw using hw

end Polygon.Transfer.NormalForm.Sectors
