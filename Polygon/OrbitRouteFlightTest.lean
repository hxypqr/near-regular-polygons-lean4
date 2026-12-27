import Polygon.OrbitRouteStationaryGap
import Polygon.OrbitSpatialClear

/-! # Physical localization requires a vertex or a nonstationary variable

Here the samples and the predecessor map are those of the actual
spatial trace. Even allowing every straight choice in each sector, if
the cuts and the links both miss the vertices then every compatible
choice has a nonzero derivative along a two-sided admissible variation. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
variable {n m k : ℕ} [NeZero n] {R : Body} {A : Piece n → Prop} {hn : 3 ≤ n}
  {hR : Regular n R} {e : Fin (k+1) → Fin n} {x : Fin (k+1) → Plane} {t : ℝ}

lemma previous_sub (i : Fin (k+1)) : previous i = i-1 := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rw [previous,Fin.cases_zero,eq_sub_iff_add_eq,Fin.last_add_one]
  · rw [previous,Fin.cases_succ,← Fin.coeSucc_eq_succ,add_sub_cancel_right]

def directChoice (e : Fin (k+1) → Fin n) (x : Fin (k+1) → Plane)
    (t : ℝ) (w : Fin (k+1) → List (Fin n)) : Prop :=
  ∀ i, w i ∈ wallWords (e i) ∧ dist (Path.iso 0 (w i) (x i)) (x (previous i)) = t

def adjoining (z : space n) (w : Fin (k+1) → List (Fin n))
    (x : Fin (k+1) → Plane) (i : Fin (k+1)) (p : Plane) :=
  dist (Path.iso z (w i) p) (x (previous i)) +
    dist (Path.iso z (w (i+1)) (x (i+1))) p

theorem Flights.direct (h : Flights e t x)
    (hc : ∀ i, cornerTime 0 (e i) (x (previous i)) (x i) ≠ t) :
    ∃ w, directChoice e x t w := by
  choose w hw using fun i => (show ∃ w ∈ wallWords (e i),
    dist (Path.iso 0 w (x i)) (x (previous i)) = t from (h i).resolve_left (hc i))
  exact ⟨w,hw⟩

lemma directChoice.short {w : Fin (k+1) → List (Fin n)} (hw : directChoice e x t w)
    (i : Fin (k+1)) : (w i).length ≤ 2 := by
  have hi := (hw i).1
  simp only [wallWords,Finset.mem_insert,Finset.mem_singleton] at hi
  rcases hi with hi|hi|hi|hi|hi <;> simp [hi]

variable (h₅ : 5 ≤ n) (S : Shear.Selection n A (Fin m)) (hm : 3 ≤ m)

include h₅ hm in
theorem Subdivision.nonstationary (P : Subdivision hn hR (∑ i, S.length i))
    {e : Fin (P.n+1) → Fin n} {x : Fin (P.n+1) → Plane}
    (hx : ∀ i, x i ∈ (body hn hR 0).pts) (ha : ∀ i j, x i ≠ tip (N:=n) j)
    {w : Fin (P.n+1) → List (Fin n)} (hw : directChoice e x P.t w) :
    ∃ (i : Fin (P.n+1)) (d : Plane),
      (∀ᶠ r : ℝ in 𝓝 0, x i + r • d ∈ (body hn hR 0).pts) ∧
      deriv (fun r : ℝ => adjoining 0 w x i (x i + r • d)) 0 ≠ 0 := by
  by_contra! hh
  have H : CriticalLoop 0 (body hn hR 0) x w P.t := by
    refine ⟨P.pos,hx,ha,hw.short,?_,?_⟩
    · intro i
      rw [← previous_sub];exact (hw i).2
    intro i d hd
    simpa only [adjoining,previous_sub] using hh i d hd
  obtain ⟨δ,hδ,_,hgap⟩ := stationary_gap h₅ hR S hm P.n
  have he := hgap.self_of_nhds H
  rw [add_mul,one_mul,P.duration,sub_self,abs_zero] at he
  exact hδ.not_ge he

include h₅ hm in
theorem Subdivision.flight_test (P : Subdivision hn hR (∑ i, S.length i))
    {e : Fin (P.n+1) → Fin n} {x : Fin (P.n+1) → Plane}
    (hx : ∀ i, x i ∈ (body hn hR 0).pts) (hf : Flights e P.t x) :
    (∃ i j, x i = tip (N:=n) j) ∨
    (∃ i, cornerTime 0 (e i) (x (previous i)) (x i) = P.t) ∨
    ((∃ w, directChoice e x P.t w) ∧
      ∀ w, directChoice e x P.t w → ∃ (i : Fin (P.n+1)) (d : Plane),
        (∀ᶠ r : ℝ in 𝓝 0, x i + r • d ∈ (body hn hR 0).pts) ∧
        deriv (fun r : ℝ => adjoining 0 w x i (x i + r • d)) 0 ≠ 0) := by
  by_cases ha : ∃ i j, x i = tip (N:=n) j
  · exact .inl ha
  by_cases hc : ∃ i, cornerTime 0 (e i) (x (previous i)) (x i) = P.t
  · exact .inr (.inl hc)
  push Not at ha hc
  exact .inr (.inr ⟨hf.direct hc,fun _ hw => P.nonstationary h₅ S hm hx ha hw⟩)

end Polygon.Transfer.NormalForm.Sectors
