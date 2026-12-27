import Polygon.OrbitRouteGap
import Polygon.OrbitShearLeaf

/-! # A uniform window excluding all vertex-free returns

No continuity of an orbit or its base point is needed. The norm of the
translation of the doubled word varies continuously. Even when a
period degenerates, its reference square is in the trace field. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real Filter Topology OrbitMark Unfolding
variable {n m : ℕ} [NeZero n] {K : Body} {x : space n} {A : Piece n → Prop}

def Period (x : space n) (K : Body) (p : Plane) (w : List (Fin n)) : Prop :=
  let y := Path.iso x w p
  y ≠ p ∧ Path.iso x w y - y = y - p ∧ TimedRun x K p (y-p) w (dist y p)

lemma Period.length {p : Plane} {w : List (Fin n)} (h : Period x K p w) :
    doubled w x = dist (Path.iso x w p) p := closed_length h.1 h.2.1

theorem free_gap (hn : 5 ≤ n) (hK : Regular n K) (S : Selection n A (Fin m))
    (hm : 3 ≤ m) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ x in 𝓝 (0 : space n), ∀ (p : Plane) (w : List (Fin n)),
      Period x (OrbitFactor.body (by omega) hK x) p w →
      δ ≤ |dist (Path.iso x w p) p - ∑ i, S.length i| := by
  let L := ∑ i, S.length i
  have hp (i) : 0 < S.length i ∧ (S.length i)^2 ∈ ground n :=
    (S.F i).root hn (S.a i)
  have hne (w : List (Fin n)) : doubled w 0 ≠ L := by
    intro he
    have hL : 0 < L := by
      haveI : NeZero m := ⟨by omega⟩
      exact Finset.sum_pos (fun i _ => (hp i).1) Finset.univ_nonempty
    have h₀ : 0 < doubled w 0 := he.symm ▸ hL
    have hh := Radicals.label_forcing (ground n) S.length (fun _ : Unit => doubled w 0) hp
      (fun _ => ⟨h₀,doubled_square (by omega) w⟩) S.dis (by simpa using he.symm)
      (by simp;omega)
    have hc := hh.1
    simp only [Fintype.card_unit,Fintype.card_fin] at hc
    omega
  obtain ⟨δ,hδ,h₁,hu⟩ := finite_gap (finite_alphabet n (L+1)) doubled
    (continuous_doubled (by omega)) L
  refine ⟨δ,hδ,h₁,?_⟩
  filter_upwards [hu,near_tables hn hK] with x hx H p w h
  change δ ≤ |dist (Path.iso x w p) p - L|
  by_contra! he
  have hw := H.word h.2.2 (B:=L+1) (by linarith [(abs_lt.mp he).2])
  rw [← h.length] at he
  exact hne w (hx w hw he)

end Polygon.Transfer.Shear.Billiard
