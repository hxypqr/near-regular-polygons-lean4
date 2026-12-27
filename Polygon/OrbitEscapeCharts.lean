import Polygon.OrbitUnfoldGate
import Polygon.OrbitRouteMovingOverlap
import Polygon.OrbitRouteTangency

/-! # Persistent full charts at a finite list of actual cut points

At each wall the label is chosen at the reference polygon. A point on
the deformed edge with the same affine parameters stays in the current
disk, so every flat chart of that disk has precisely this label. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology Set Tail Tail.Fan OrbitMark OrbitFactor
open Shear Shear.Billiard Coherent.Moving Metric
open scoped Classical ContDiff
variable {n k : ℕ} [NeZero n] {R : Body} {x : Plane} {i : Fin n}

set_option maxHeartbeats 440000 in
lemma wall_charts (h₅ : 5 ≤ n) (hR : Regular n R) (he : x ∈ Billiard.edge 0 i)
    (hnv : ∀ j : Fin n, x ≠ point j 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (0:space n),
      diskChart z (body (by omega : 3 ≤ n) hR z) x (2*d) (some i) := by
  obtain ⟨a,b,ha,hb,heq,hx⟩ := he
  let p : space n → Plane := fun z => a • point i z + b • point (i+1) z
  have hpc : ContinuousAt p 0 :=
    ((continuousAt_const (y:=a)).smul (point_smooth i).continuousAt).add
      ((continuousAt_const (y:=b)).smul (point_smooth (i+1)).continuousAt)
  have hp : p 0 = x := hx
  have he' (z : space n) : p z ∈ Billiard.edge z i := ⟨a,b,ha,hb,heq,rfl⟩
  have hsep : ∀ᶠ d in 𝓝 (0:ℝ), ∀ j : Fin n, 3*(2*d) < dist x (point j 0) := by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_lt_nhds (show 0 < dist x (point j 0)/6 from
      div_pos (dist_pos.mpr (hnv j)) (by norm_num))] with d hd
    linarith
  filter_upwards [self_mem_nhdsWithin,hsep.filter_mono nhdsWithin_le_nhds,
    (eventually_lt_nhds (show (0:ℝ) < 1/8 by norm_num)).filter_mono nhdsWithin_le_nhds]
    with d (hd : 0 < d) hsep' hsmall
  have hdist : ∀ᶠ z in 𝓝 (0:space n), ∀ j : Fin n, 3*(2*d) ≤ dist x (point j z) := by
    refine eventually_all.mpr fun j => ?_
    have hc : ContinuousAt (fun z : space n => dist x (point j z)) 0 :=
      continuousAt_const.dist (point_smooth j).continuousAt
    exact (hc.eventually (lt_mem_nhds (hsep' j))).mono fun _ h => h.le
  have hb' : ∀ᶠ z in 𝓝 (0:space n), p z ∈ ball x (2*d) :=
    hpc.eventually (isOpen_ball.mem_nhds (by rw [hp]; exact mem_ball_self (by positivity)))
  filter_upwards [near_tables h₅ hR,hdist,hb'] with z H hz hu
  have hi := H.toArena.edge_mem (he' z)
  have hi' : p z ∈ (body (by omega) hR z).pts := by
    exact (body (by omega) hR z).compact.isClosed.frontier_subset hi
  obtain ⟨m,hm⟩ := chart_of_flat (H.flat_disk hi' hu (by linarith) hz)
  rw [← hm.label H.toArena (he' z) hu]
  exact hm

lemma inside_charts (hn : 3 ≤ n) (hR : Regular n R)
    (hi : ∀ i : Fin n, face 0 i x < 1) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ᶠ z in 𝓝 (0:space n),
      diskChart z (body hn hR z) x (2*d) none := by
  have hu : ∀ᶠ p : space n × Plane in 𝓝 (0,x), ∀ i, face p.1 i p.2 < 1 :=
    eventually_all.mpr fun i => (face_continuous hn i x).eventually (gt_mem_nhds (hi i))
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp hu
  filter_upwards [(eventually_lt_nhds (half_pos hε)).filter_mono nhdsWithin_le_nhds]
    with d hd
  filter_upwards [Billiard.nearby hn hR,Metric.ball_mem_nhds (0:space n) hε] with z hz hu
  intro y hy
  apply (hz.strict y).mpr
  apply he (a:=(z,y))
  rw [mem_ball,Prod.dist_eq,max_lt_iff]
  exact ⟨mem_ball.mp hu,(mem_ball.mp hy).trans (by linarith)⟩

theorem charts (h₅ : 5 ≤ n) (hR : Regular n R) {k : ℕ} {X : Fin (k+1) → Plane}
    (hx : ∀ j, X j ∈ R.pts) (hnv : ∀ j (i : Fin n), X j ≠ point i 0) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∃ m : Fin (k+1) → Option (Fin n),
      (∀ j i, m j = some i → X j ∈ Billiard.edge 0 i) ∧
      ∀ᶠ z in 𝓝 (0:space n), ∀ j,
        diskChart z (body (by omega : 3 ≤ n) hR z) (X j) (2*d) (m j) := by
  have hn : 3 ≤ n := by omega
  have H := (Billiard.nearby hn hR).self_of_nhds
  rw [regular_zero hn hR] at H
  have he (j : Fin (k+1)) : ∃ l : Option (Fin n),
      (∀ i, l = some i → X j ∈ Billiard.edge 0 i) ∧ ∀ᶠ d in 𝓝[>] (0:ℝ),
        ∀ᶠ z in 𝓝 (0:space n), diskChart z (body hn hR z) (X j) (2*d) l := by
    by_cases ha : ∃ i : Fin n, face 0 i (X j) = 1
    · obtain ⟨i,hi⟩ := ha
      have hh := ((H.active (hx j) hi).resolve_left (hnv j i)).resolve_left (hnv j (i+1))
      exact ⟨some i,fun _ h => Option.some.inj h ▸ hh,wall_charts h₅ hR hh (hnv j)⟩
    exact ⟨none,by simp,inside_charts hn hR fun i => ((H.inside _).mp (hx j) i).lt_of_ne
      (fun h => ha ⟨i,h⟩)⟩
  choose m hm h using he
  filter_upwards [eventually_all.mpr h] with d hd
  exact ⟨m,hm,eventually_all.mpr hd⟩

end Polygon.Transfer.NormalForm.Sectors.Unfold
