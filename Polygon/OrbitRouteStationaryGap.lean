import Polygon.OrbitRouteCycle
import Polygon.OrbitRouteFree

/-! # No vertex-free stationary cycle near the selected total length

The travel words here need not pass a feasibility test. This is a
uniform exclusion even for all formal choices among the five direct
images at each time cut, including cuts at open edges. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Set Filter Topology OrbitMark Unfolding
variable {n m : ℕ} [NeZero n] {K : Body} {A : Piece n → Prop}

theorem selected_not_doubled (hn : 5 ≤ n) (S : Selection n A (Fin m)) (hm : 3 ≤ m)
    (w : List (Fin n)) : doubled w 0 ≠ ∑ i, S.length i := by
  intro he
  haveI : NeZero m := ⟨by omega⟩
  have hp (i) : 0 < S.length i ∧ (S.length i)^2 ∈ ground n :=
    (S.F i).root hn (S.a i)
  have hL : 0 < doubled w 0 := he.symm ▸ Finset.sum_pos (fun i _ => (hp i).1)
    Finset.univ_nonempty
  have hh := Radicals.label_forcing (ground n) S.length (fun _ : Unit => doubled w 0) hp
    (fun _ => ⟨hL,doubled_square (by omega) w⟩) S.dis (by simpa using he.symm)
    (by simp;omega)
  have hc := hh.1
  simp only [Fintype.card_unit,Fintype.card_fin] at hc
  omega

theorem stationary_gap (hn : 5 ≤ n) (hK : Regular n K)
    (S : Selection n A (Fin m)) (hm : 3 ≤ m) (k : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ z in 𝓝 (0 : space n),
      ∀ {x : Fin (k+1) → Plane} {w : Fin (k+1) → List (Fin n)} {t : ℝ},
      CriticalLoop z (OrbitFactor.body (by omega) hK z) x w t →
      δ ≤ |((k:ℝ)+1)*t - ∑ i, S.length i| := by
  have hs := finite_lists (Set.finite_univ (α:=Fin n)) (3*(k+1))
  obtain ⟨δ,hδ,h₁,hu⟩ := finite_gap hs doubled (continuous_doubled (by omega)) (∑ i, S.length i)
  refine ⟨δ,hδ,h₁,?_⟩
  filter_upwards [hu,nearby (by omega) hK,Tail.Fan.normal_data (by omega) hK] with z hz H G x w t h
  obtain ⟨l,hl,he⟩ := h.unfold_return H G
  rw [← he]
  exact le_of_not_gt fun hh => selected_not_doubled hn S hm l (hz l ⟨fun _ _ => trivial,hl⟩ hh)

end Polygon.Transfer.Shear.Billiard
