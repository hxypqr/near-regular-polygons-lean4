import Polygon.OrbitRouteFlightTest
import Polygon.OrbitRouteTimedLoop
import Polygon.OrbitSpatialTimedCover

/-! # Nonstationary phase for the merged time slots away from all tip fronts -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
variable {n m k : ℕ} [NeZero n] {R : Body} {A : Piece n → Prop} {hn : 3 ≤ n}
  {hR : Regular n R} {e : Fin (k+1) → Fin n} {x : Fin (k+1) → Plane}
  {T : Fin (k+1) → ℝ} {r : ℝ}

def timedChoice (e : Fin (k+1) → Fin n) (x : Fin (k+1) → Plane)
    (T : Fin (k+1) → ℝ) (w : Fin (k+1) → List (Fin n)) : Prop :=
  ∀ i, w i ∈ wallWords (e i) ∧ dist (Path.iso 0 (w i) (x i)) (x (previous i)) = T i

def HasVariation (K : Body) (x : Fin (k+1) → Plane)
    (w : Fin (k+1) → List (Fin n)) : Prop :=
  ∃ (i : Fin (k+1)) (d : Plane),
    (∀ᶠ u : ℝ in 𝓝 0, x i + u • d ∈ K.pts) ∧
    deriv (fun u : ℝ => adjoining 0 w x i (x i + u • d)) 0 ≠ 0

theorem timedChoice.variation (h₅ : 5 ≤ n) (S : Shear.Selection n A (Fin m))
    (hm : 3 ≤ m) (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = ∑ j, S.length j)
    (hr : 0 < r) (hx : ∀ i, x i ∈ outerRegion n (body hn hR 0) r)
    {w : Fin (k+1) → List (Fin n)} (hw : timedChoice e x T w) :
    HasVariation (body hn hR 0) x w := by
  by_contra hh
  unfold HasVariation at hh
  push Not at hh
  have H : TimedLoop 0 (body hn hR 0) x w T := by
    refine ⟨ht,fun i => (hx i).1,?_,?_,?_,?_⟩
    · exact fun i j => (dist_pos.mp ((half_pos hr).trans_le ((hx i).2 j)))
    · intro i
      have hi := (hw i).1
      simp only [wallWords,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with hi|hi|hi|hi|hi <;> simp [hi]
    · intro i
      rw [← previous_sub];exact (hw i).2
    intro i d hd
    simpa only [adjoining,previous_sub] using hh i d hd
  obtain ⟨δ,hδ,_,hgap⟩ := timed_gap h₅ hR S hm k
  have he := hgap.self_of_nhds H
  rw [hs,sub_self,abs_zero] at he
  exact hδ.not_ge he

theorem TimedFlights.flight_test (h₅ : 5 ≤ n) (S : Shear.Selection n A (Fin m))
    (hm : 3 ≤ m) (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = ∑ j, S.length j)
    (hr : 0 < r) (hx : ∀ i, x i ∈ outerRegion n (body hn hR 0) r)
    (hf : TimedFlights e T x) :
    (∃ i, cornerTime 0 (e i) (x (previous i)) (x i) = T i) ∨
    ((∃ w, timedChoice e x T w) ∧
      ∀ w, timedChoice e x T w → HasVariation (body hn hR 0) x w) := by
  by_cases hc : ∃ i, cornerTime 0 (e i) (x (previous i)) (x i) = T i
  · exact .inl hc
  push Not at hc
  choose w hw using fun i => (show ∃ w ∈ wallWords (e i),
    dist (Path.iso 0 w (x i)) (x (previous i)) = T i from (hf i).resolve_left (hc i))
  exact .inr ⟨⟨w,hw⟩,fun _ hp => hp.variation h₅ S hm ht hs hr hx⟩

end Polygon.Transfer.NormalForm.Sectors
