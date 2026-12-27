import Polygon.OrbitSpatialCandidate

/-! # A common threshold for all paths, all edge labels and all apertures -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

open Metric

theorem cover_of_exclusion (K : Body) (t : ℝ) {ι : Type}
    (H : (Fin (n+1) → Fin N) → (Fin (n+1) → Plane) → Prop)
    (hH : ∀ e x, (∀ i, x i ∈ K.pts) → Walk advance t x → ¬ H e x →
      ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), Exclude e t w.1 w.2)
    (U : (Fin (n+1) → Fin N) → ι → Set (Fin (n+1) → Plane))
    (ho : ∀ e i, IsOpen (U e i))
    (hc : ∀ e x, (∀ i, x i ∈ K.pts) → Walk advance t x → H e x →
      ∃ j, x ∈ U e j) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : Fin (n+1) → Plane, (∀ i, x i ∈ K.pts) →
      Walk advance (t + 2*ε) x → ∀ e, (∃ j, closedBall x ε ⊆ U e j) ∨ Exclude e t ε x := by
  have hk : IsCompact {x : Fin (n+1) → Plane | ∀ i, x i ∈ K.pts} := by
    simpa [Set.pi,Set.setOf_forall] using
      (isCompact_pi_infinite (s:=fun _ : Fin (n+1) => K.pts) (fun _ => K.compact))
  apply hk.eventually_forall_of_forall_eventually
  intro x hx
  by_cases hw : Walk advance t x
  · have he (e : Fin (n+1) → Fin N) : ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x),
        (∃ j, closedBall w.2 w.1 ⊆ U e j) ∨ Exclude e t w.1 w.2 := by
      by_cases hh : H e x
      · obtain ⟨j,hj⟩ := hc e x hx hw hh
        obtain ⟨r,hr,hj'⟩ := Metric.mem_nhds_iff.mp ((ho e j).mem_nhds hj)
        have ht : ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x), w.1 + dist w.2 x < r :=
          (continuous_fst.add (continuous_snd.dist continuous_const)).continuousAt.eventually
            (gt_mem_nhds (by simpa using hr))
        filter_upwards [ht] with w hw
        refine Or.inl ⟨j,fun y hy => hj' (Metric.mem_ball.mpr ?_)⟩
        exact (dist_triangle y w.2 x).trans_lt
          ((add_le_add_left (Metric.mem_closedBall.mp hy) _).trans_lt hw)
      filter_upwards [hH e x hx hw hh] with w hw using Or.inr hw
    filter_upwards [eventually_all.mpr he] with w hw _ using hw
  · unfold Walk at hw
    push Not at hw
    obtain ⟨i,hi⟩ := hw
    have ht : ∀ᶠ w : ℝ × (Fin (n+1) → Plane) in 𝓝 (0,x),
        t + 2*w.1 < dist (w.2 (advance i)) (w.2 i) :=
      (show Continuous (fun w : ℝ × (Fin (n+1) → Plane) => t + 2*w.1) by fun_prop).continuousAt.eventually_lt
        (show Continuous (fun w : ℝ × (Fin (n+1) → Plane) => dist (w.2 (advance i)) (w.2 i))
          by fun_prop).continuousAt (by simpa using hi)
    filter_upwards [ht] with w hw he using (not_le.mpr hw (he i)).elim

theorem candidate_cover (hn : 3 ≤ N) (K : Body) (t : ℝ) {ι : Type}
    (U : (Fin (n+1) → Fin N) → ι → Set (Fin (n+1) → Plane))
    (ho : ∀ e i, IsOpen (U e i))
    (hc : ∀ e x, (∀ i, x i ∈ K.pts) → Walk advance t x → Candidate e t x →
      ∃ j, x ∈ U e j) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x : Fin (n+1) → Plane, (∀ i, x i ∈ K.pts) →
      Walk advance (t + 2*ε) x → ∀ e, (∃ j, closedBall x ε ⊆ U e j) ∨ Exclude e t ε x := by
  exact cover_of_exclusion K t (fun e x => Candidate e t x)
    (fun _ _ _ _ h => not_candidate hn h) U ho hc

end Polygon.Transfer.NormalForm.Sectors
