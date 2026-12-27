import Polygon.OrbitRouteContactArc
import Polygon.OrbitRouteIsolation

/-! # Recovery of the enumerated arms from stationary sampled paths

An arc between consecutive visited vertices may contain any positive
number of short flights and arbitrary closed-side sampling points.
The classification recovers the physical lengths and bearings, not
merely the labels of a formal piece partition. -/
noncomputable section
namespace Polygon.Transfer.Shear.IsolatedWindow
open Real Set Filter Topology OrbitMark OrbitMark.Closing Axis Billiard Billiard.Angular
variable {n m k r : ℕ} [NeZero n] [NeZero m] {K : Body}
    {h₅ : 5 ≤ n} {hK : Regular n K}
    {S : Selection n (canonical h₅).available (Fin m)} {O : Fin k → Order n m (Fin m)}
    (I : IsolatedWindow h₅ hK S O)

lemma leg_table (hn : 5 ≤ n) (hK : Regular n K)
    {a b : Fin r → Fin n} {x y : Fin r → Plane} {N : Fin r → ℕ} {t : Fin r → ℝ}
    (h : ∀ i, ContactArc (0 : space n) K (point (a i) 0) (x i) (y i) (point (b i) 0) (N i) (t i)) :
    ∃ M : Fin r → Leg n, (∀ i, PhysicalLeg K (M i) 0) ∧
      (∀ i, (M i).start = a i) ∧ (∀ i, (M i).finish = b i) ∧
      (∀ i, (M i).length 0 = t i) ∧
      ∀ i, outgoing (M i) = t i • unitDir (x i - point (a i) 0) := by
  have hs : 3 ≤ n := by omega
  have G := (Tail.Fan.normal_data hs hK).self_of_nhds
  rw [regular_zero hs hK] at G
  choose M h₁ h₂ _ h₄ h₅ h₆ using fun i => (h i).physical (regular hs hK) G
  refine ⟨M,h₅,h₁,h₂,h₄,fun i => ?_⟩
  rw [outgoing,h₁,h₂,h₆,add_sub_cancel_left]

include I

theorem count [NeZero r]
    {a b : Fin r → Fin n} {x y : Fin r → Plane} {N : Fin r → ℕ} {t : Fin r → ℝ}
    (h : ∀ i, ContactArc (0 : space n) K (point (a i) 0) (x i) (y i) (point (b i) 0) (N i) (t i))
    (ht : |(∑ i, t i) - ∑ j, S.length j| < I.gap) : m ≤ r := by
  obtain ⟨M,hm,_,_,hl,_⟩ := leg_table h₅ hK h
  apply I.shorter (fun i => Piece.single (M i))
  · intro i L hL
    change L ∈ [M i] at hL
    exact (List.mem_singleton.mp hL).symm ▸ hm i
  simpa only [Piece.single_len,hl] using ht

theorem arms
    {a : Fin m → Fin n} {x y : Fin m → Plane} {N : Fin m → ℕ} {t : Fin m → ℝ}
    (h : ∀ i, ContactArc (0 : space n) K (point (a i) 0) (x i) (y i) (point (a (i+1)) 0) (N i) (t i))
    (ht : |(∑ i, t i) - ∑ j, S.length j| < I.gap) :
    (∑ i, t i) = (∑ j, S.length j) ∧
    (∀ σ : Equiv.Perm (Fin m), (∀ j, t (σ j) = t j) → σ = 1) ∧
    ∃ l, ∀ i, let M := (O l).legs h₅ S i
              M.start = a i ∧ M.finish = a (i+1) ∧ M.length 0 = t i ∧
                outgoing M = t i • unitDir (x i - point (a i) 0) := by
  obtain ⟨M,hm,ha,hb,hl,hu⟩ := leg_table h₅ hK h
  have hh : ∀ i, ∀ L ∈ (Piece.single (M i)).start :: (Piece.single (M i)).rest,
      PhysicalLeg K L 0 := by
    intro i L hL
    change L ∈ [M i] at hL
    exact (List.mem_singleton.mp hL).symm ▸ hm i
  have hj (i) : (Piece.single (M (i-1))).finish = (Piece.single (M i)).start.start := by
    change (M (i-1)).finish = (M i).start
    rw [ha,hb,sub_add_cancel]
  obtain ⟨he,_,hf,l,hg⟩ := I.critical (fun i => Piece.single (M i)) hh hj
    (by simpa only [Piece.single_len,hl] using ht)
  simp only [Piece.single_len,hl] at he hf
  refine ⟨he,hf,l,fun i => ?_⟩
  rw [hg]
  exact ⟨ha i,hb i,hl i,hu i⟩

end Polygon.Transfer.Shear.IsolatedWindow
