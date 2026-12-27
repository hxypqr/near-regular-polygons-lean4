import Polygon.OrbitRouteStationaryGap

/-! # Stationary loops for unequal positive flight times -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open scoped Fin.CommRing
open Real Set Filter Topology OrbitMark
variable {n k : ℕ} [NeZero n] {z : space n} {K : Body}
  {x : Fin (k+1) → Plane} {w : Fin (k+1) → List (Fin n)} {t : Fin (k+1) → ℝ}

/-- Each mark may be varied with its two neighbours held fixed.
The words are oriented from predecessor to current index. -/
structure TimedLoop (z : space n) (K : Body) (x : Fin (k+1) → Plane)
    (w : Fin (k+1) → List (Fin n)) (t : Fin (k+1) → ℝ) : Prop where
  pos : ∀ i, 0 < t i
  inside : ∀ i, x i ∈ K.pts
  away : ∀ i j, x i ≠ point j z
  short : ∀ i, (w i).length ≤ 2
  timing : ∀ i, dist (Path.iso z (w i) (x i)) (x (i-1)) = t i
  stationary : ∀ i, CriticalAt K (fun p => dist (Path.iso z (w i) p) (x (i-1)) +
    dist (Path.iso z (w (i+1)) (x (i+1))) p) (x i)

namespace TimedLoop
variable (h : TimedLoop z K x w t)
include h

lemma test (i : Fin (k+1)) :
    CriticalAt K (broken (Path.iso z (w i).reverse (x (i-1)))
      (Path.iso z (w (i+1)) (x (i+1)))) (x i) := by
  have he : broken (Path.iso z (w i).reverse (x (i-1)))
      (Path.iso z (w (i+1)) (x (i+1))) =
      fun p => dist (Path.iso z (w i) p) (x (i-1)) +
        dist (Path.iso z (w (i+1)) (x (i+1))) p := by
    funext p
    rw [broken,dist_comm p (Path.iso z (w (i+1)) _),dist_eq_norm,reverse_length,←dist_eq_norm]
  rw [he]
  exact h.stationary i

lemma link (i : Fin (k+1)) :
    StationaryArc z K (x (i-1)) (Path.iso z (w i) (x i))
      (Path.iso z (w i).reverse (x (i-1))) (x i) 1 (t i) := by
  rw [← h.timing i]
  exact .direct _ _ _ (h.short i) ((h.timing i).symm ▸ h.pos i)

theorem stretch (i : Fin (k+1)) (m : ℕ) :
    StationaryArc z K (x (i-1)) (Path.iso z (w i) (x i))
      (Path.iso z (w (i+(m : Fin (k+1)))).reverse (x (i+(m : Fin (k+1))-1))) (x (i+(m : Fin (k+1))))
      (m+1) (∑ j ∈ Finset.range (m+1), t (i + (Nat.cast j : Fin (k+1)))) := by
  induction m with
  | zero => simpa using h.link i
  | succ m ih =>
    have hl := h.link (i+(m : Fin (k+1))+1)
    rw [add_sub_cancel_right] at hl
    have hh := ih.join hl (h.inside _) (h.away _) (h.test _)
    rw [Finset.sum_range_succ,Nat.cast_succ,←add_assoc i,add_sub_cancel_right]
    exact hh

theorem unfold_return (H : Arena z K) (G : Tail.Fan.NormalData K z) :
    ∃ w' : List (Fin n), w'.length ≤ 3*(k+1) ∧
      doubled w' z = ∑ i, t i := by
  have hs := h.stretch 0 k
  have hk : (0:Fin (k+1))+(k : Fin (k+1)) = 0-1 := by
    apply eq_sub_iff_add_eq.mpr
    rw [zero_add,← Nat.cast_succ,Fin.natCast_self]
  rw [hk] at hs
  have ht := h.test (0-1)
  rw [sub_add_cancel] at ht
  have he := hs.loop H G (h.inside _) (h.away _) ht
  simp only [zero_add,←Fin.sum_univ_eq_sum_range,Fin.cast_val_eq_self] at he
  exact he

end TimedLoop

variable {m : ℕ} {A : Piece n → Prop}

theorem timed_gap (hn : 5 ≤ n) (hK : Regular n K)
    (S : Selection n A (Fin m)) (hm : 3 ≤ m) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ z in 𝓝 (0 : space n),
      ∀ {x : Fin (k+1) → Plane} {w : Fin (k+1) → List (Fin n)} {t : Fin (k+1) → ℝ},
      TimedLoop z (OrbitFactor.body (by omega) hK z) x w t →
      δ ≤ |(∑ i, t i) - ∑ i, S.length i| := by
  have hs := finite_lists (Set.finite_univ (α:=Fin n)) (3*(k+1))
  obtain ⟨δ,hδ,h₁,hu⟩ := finite_gap hs doubled (continuous_doubled (by omega)) (∑ i, S.length i)
  refine ⟨δ,hδ,h₁,?_⟩
  filter_upwards [hu,nearby (by omega) hK,Tail.Fan.normal_data (by omega) hK] with z hz H G x w t h
  obtain ⟨l,hl,he⟩ := h.unfold_return H G
  rw [← he]
  exact le_of_not_gt fun hh => selected_not_doubled hn S hm l (hz l ⟨fun _ _ => trivial,hl⟩ hh)

end Polygon.Transfer.Shear.Billiard
