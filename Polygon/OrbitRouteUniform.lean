import Polygon.OrbitRouteTangency
import Polygon.OrbitRouteFoci

/-! # A uniform nonstationary direction at a closed polygonal cut

The phase is tested with the actual moving foci and two independently
perturbed frequencies. At a boundary sample the two-sided direction
moves with the wall, so translating the integration variable preserves
the local integration domain. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
open Cone Cone.Slab.Slice
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {x : Fin (k+1) → Plane} {w : Fin (k+1) → List (Fin n)}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {i : Fin (k+1)} {p q r : ℝ}

/-- The same positive radius controls marks, all samples, both
frequencies, and the allowed translations on the moving domain. -/
def Sliding (hn : 3 ≤ n) (hK : Regular n K) (x : Fin (k+1) → Plane)
    (w : Fin (k+1) → List (Fin n)) (i : Fin (k+1)) (p q : ℝ) : Prop :=
  ∃ (D : space n → Plane) (ε δ : ℝ), ContinuousAt D 0 ∧ 0 < ε ∧ 0 < δ ∧
    ∀ z ∈ Metric.closedBall (0:space n) ε, ∀ y ∈ Metric.closedBall x ε,
      (∀ u : ℝ, |u| ≤ ε →
        (y i + u • D z ∈ (body hn hK z).pts ↔ y i ∈ (body hn hK z).pts)) ∧
      ∀ a ∈ Metric.closedBall p ε, ∀ b ∈ Metric.closedBall q ε,
        Good (D z) (routeFoci z w y i a b) ∧
        δ ≤ |deriv (fun u : ℝ => weightedPair z w y i a b (y i + u • D z)) 0|

theorem sliding_of_good (hr : 0 < r) (hx : x i ∈ outerRegion n (body hn hK 0) r)
    {d : Plane} (hd : ∀ᶠ u : ℝ in 𝓝 0, x i + u • d ∈ (body hn hK 0).pts)
    (hg : Good d (routeFoci 0 w x i p q)) : Sliding hn hK x w i p q := by
  obtain ⟨D,he,hc,ρ,hρ,hv⟩ := local_translation hn hK hx.1
    (fun l => dist_pos.mp ((half_pos hr).trans_le (hx.2 l))) hd
  obtain ⟨R,hR,hv'⟩ := Metric.mem_nhds_iff.mp hv
  rw [←he] at hg
  obtain ⟨ε,δ,hε,hδ,hu⟩ := RouteGradient.uniform hn D hc hg
  let η := min ε (min (ρ/2) (R/2))
  have h₁ : η ≤ ε := min_le_left _ _
  have h₂ : η < ρ := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hρ)
  have h₃ : η < R := lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hR)
  refine ⟨D,η,δ,hc,lt_min hε (lt_min (half_pos hρ) (half_pos hR)),hδ,?_⟩
  intro z hz y hy
  constructor
  · have hz' := Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hz).trans_lt h₃)
    have hy' := ((dist_le_pi_dist y x i).trans (Metric.mem_closedBall.mp hy)).trans_lt h₂
    exact fun u h => hv' hz' (y i) hy' u (h.trans_lt h₂)
  have hsub {α : Type} [PseudoMetricSpace α] {z : α} :
      Metric.closedBall z η ⊆ Metric.closedBall z ε := Metric.closedBall_subset_closedBall h₁
  exact fun a ha b hb => hu z (hsub hz) y (hsub hy) a (hsub ha) b (hsub hb)

theorem HasVariation.uniform (hr : 0 < r)
    (hx : ∀ i, x i ∈ outerRegion n (body hn hK 0) r)
    (hv : HasVariation (body hn hK 0) x w) (hw : timedChoice e x T w)
    (ht : ∀ i, 0 < T i) : ∃ i, Sliding hn hK x w i 1 1 := by
  obtain ⟨i,d,hd,hh⟩ := hv
  have h₁ := (hw i).2
  have h₂ := (hw (i+1)).2
  rw [previous_sub,add_sub_cancel_right,dist_comm] at h₂
  have ha : x i ≠ Path.iso 0 (w i).reverse (x (previous i)) := by
    apply dist_pos.mp
    rw [dist_eq_norm,reverse_length,←dist_eq_norm,h₁]
    exact ht i
  have hb : x i ≠ Path.iso 0 (w (i+1)) (x (i+1)) := dist_pos.mp ((ht _).trans_eq h₂.symm)
  refine ⟨i,sliding_of_good hr (hx i) hd ⟨ha,hb,one_ne_zero,one_ne_zero,?_⟩⟩
  rw [←weightedPair_deriv d ha hb]
  simpa only [weightedPair,one_mul,adjoining] using hh

end Polygon.Transfer.NormalForm.Sectors
