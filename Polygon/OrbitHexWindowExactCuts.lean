import Polygon.OrbitHexWindowExactLengths
import Polygon.OrbitHexWavePeriod
import Polygon.OrbitRouteCount

/-! # Exact number of corner arrivals for a stationary hexagonal plan

This works before any identification of critical images or evaluation
of oscillatory integrals. It also covers the cyclic join of a schedule. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis
open Cone Cone.Slab Hexagon Hexagon.Packet Hexagon.Physical
variable {k : ℕ} {K : Body} {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin 6}
    {T : Fin (k+1) → ℝ} {j : Fin 12}

private lemma iso_run (w : List (Fin 6)) (p : Plane) : Path.iso 0 w p = Hexagon.Physical.run w p := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    change fire i (Path.iso 0 w p) = fire i (Hexagon.Physical.run w p)
    rw [ih]

/-- A reflected return word, including an orientation-reversing word,
cannot pass the doubled-displacement test at any selected length. -/
theorem hex_not_doubled (j : Fin 12) (w : List (Fin 6)) :
    doubled w 0 ≠ baseLength (trials j) := by
  have hz : Lattice 0 := ⟨0,0,by push_cast;ext i;fin_cases i <;> simp [lat]⟩
  intro he
  apply no_period j
  rw [← he,doubled,iso_run,div_pow]
  exact Hexagon.Radical.base.div_mem (hz.run_mem _).sq
    (Hexagon.Radical.base.pow_mem (by simp) _)

theorem hex_variation {hn : 3 ≤ 6} {hK : Regular 6 K}
    (ht : ∀ i, 0 < T i) (hs : ∑ i, T i = baseLength (trials j))
    {r : ℝ} (hr : 0 < r) (hx : ∀ i, X i ∈ outerRegion 6 (body hn hK 0) r)
    {w : Fin (k+1) → List (Fin 6)} (hw : timedChoice e X T w) :
    HasVariation (body hn hK 0) X w := by
  by_contra hh
  unfold HasVariation at hh
  push Not at hh
  have H : TimedLoop 0 (body hn hK 0) X w T := by
    refine ⟨ht,fun i => (hx i).1,?_,?_,?_,?_⟩
    · exact fun i j => dist_pos.mp ((half_pos hr).trans_le ((hx i).2 j))
    · intro i
      have hi := (hw i).1
      simp only [wallWords,Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with hi|hi|hi|hi|hi <;> simp [hi]
    · intro i
      rw [← previous_sub];exact (hw i).2
    intro i d hd
    simpa only [adjoining,previous_sub] using hh i d hd
  obtain ⟨w',_,he⟩ := H.unfold_return (nearby hn hK).self_of_nhds
    (Tail.Fan.normal_data hn hK).self_of_nhds
  exact hex_not_doubled j w' (he.trans hs)

namespace CornerPlan
variable {C : CornerPlan e T X}

theorem hex_nonempty (hK : Regular 6 K) (ht : ∀ i, 0 < T i)
    (hs : ∑ i, T i = baseLength (trials j)) (h : C.Located K)
    (hv : ¬C.Varies K) : C.cuts.Nonempty := by
  by_contra hh
  have hn : 3 ≤ 6 := by decide
  have G := (Tail.Fan.normal_data hn hK).self_of_nhds
  rw [regular_zero hn hK] at G
  have he (i) : i ∉ C.cuts := fun hi => hh ⟨i,hi⟩
  have H : TimedLoop 0 K X (developments e C.image) T := by
    refine ⟨ht,h.inside,h.off,fun _ => flightWord_short ..,?_,?_⟩
    · intro i
      rw [← previous_sub]
      exact (route_data (by decide : 5 ≤ 6) G (h.inside _) (h.inside _) (h.off _ _)
        (h.off _ _) (ht i) _ _ (Finset.mem_sigma.mp (C.direct i (he i))).2).1
    intro i
    have hc := C.critical hv i
    rw [before,after,if_neg (he i),if_neg (he (i+1)),previous_sub] at hc
    have hw (p : Plane) : broken (Path.iso 0 (developments e C.image i).reverse (X (i-1)))
        (Path.iso 0 (developments e C.image (i+1)) (X (i+1))) p =
        dist (Path.iso 0 (developments e C.image i) p) (X (i-1)) +
        dist (Path.iso 0 (developments e C.image (i+1)) (X (i+1))) p := by
      rw [broken,dist_comm p (Path.iso 0 (developments e C.image (i+1)) _),
        dist_eq_norm,reverse_length,←dist_eq_norm]
    rw [funext hw] at hc
    exact hc
  obtain ⟨u,_,hu⟩ := H.unfold_return (regular hn hK) G
  exact hex_not_doubled j u (hu.trans hs)

lemma hex_integer {m : ℕ} [NeZero m] (hc : C.cuts.card = m)
    (hK : Regular 6 K) (h : C.Located K) (hv : ¬C.Varies K) (i : Fin m) :
    0 < length hc i ∧ ∃ n : ℤ, (length hc i)^2 = (n:ℝ) := by
  have hn : 3 ≤ 6 := by decide
  have G := (Tail.Fan.normal_data hn hK).self_of_nhds
  rw [regular_zero hn hK] at G
  obtain ⟨M,_,_,_,he,_,_⟩ := (arc hc h hv i).physical (regular hn hK) G
  obtain ⟨x,y,hxy⟩ := outgoing_mem M
  rw [← he]
  exact ⟨norm_pos_iff.mpr (sub_ne_zero.mpr M.nonzero),_,norm_integer hxy⟩

/-- No four-hit or higher stationary plans survive at the selected lengths.
All three lengths are uniquely labelled and adjacent arcs cannot merge. -/
theorem hex_three (hK : Regular 6 K) (ht : ∀ i, 0 < T i)
    (hs : ∑ i, T i = baseLength (trials j)) (h : C.Located K)
    (hv : ¬C.Varies K) :
    ∃ hc : C.cuts.card = 3,
      (∃! f : Equiv.Perm (Fin 3), ∀ i, length hc (f i) = segment j i) ∧
      Function.Injective (length hc) ∧ Pairwise fun i k =>
        (length hc i + length hc k)^2 ∉ Hexagon.Radical.base := by
  haveI : NeZero C.cuts.card :=
    ⟨(Finset.card_pos.mpr (hex_nonempty hK ht hs h hv)).ne'⟩
  have hu : C.cuts.card = C.cuts.card := rfl
  have hc : C.cuts.card = 3 := by
    simpa only [Fintype.card_fin] using
      (integer_forced j _ (hex_integer hu hK h hv) ((duration hu).trans hs)).1
  exact ⟨hc,(integer_forced j _ (hex_integer hc hK h hv) ((duration hc).trans hs)).2⟩

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
