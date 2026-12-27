import Polygon.OrbitCylinderWordBound

/-! # A reduction of circuit recovery to a finite set of short-ray tests -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Layout
open OrbitMark Axis Billiard
variable {n m r : ℕ} [NeZero n] {K : Body}
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (S : Selection n (canonical h₅).available (Fin m))

theorem finite_tests (hf : S.F = T.sample h₅ h₆) (hK : Regular n K) :
    ∃ W : Fin m → Finset (Leg n), (∀ i, (W i).card ≤ n * ((n-2)*2)) ∧
      ∀ i M, M ∈ W i ↔ Trajectory K M 0 ∧ S.copy i M := by
  classical
  have hh (i : Fin m) := T.word_bound h₅ h₆ hK i (S.pos i) (hf ▸ S.iso i)
  let W (i) := (hh i).1.toFinset
  refine ⟨W,fun i => ?_,fun i M => ?_⟩
  · simpa only [W,Set.ncard_eq_toFinset_card _ (hh i).1] using (hh i).2
  · rw [Selection.copy,hf]
    exact Set.Finite.mem_toFinset _

variable [NeZero r]

theorem recover (hf : S.F = T.sample h₅ h₆) (hm : 3 ≤ m) (hK : Regular n K)
    (ht : S.checked) (p : Fin r → Piece n)
    (hphys : ∀ j, Trajectory K (p j).start 0)
    (htest : ∀ i, ∀ M ∈ T.candidates h₅ h₆ K i (S.a i),
      (S.F i).FromShort K (S.a i) M)
    (hp : ∀ j, ∀ q ∈ (p j).start :: (p j).rest,
      (canonical h₅).available (Piece.single q))
    (hj : ∀ j, (p (j-1)).finish = (p j).start.start)
    (hs : ∑ i, S.length i = ∑ j, (p j).len) (hc : r ≤ m) :
    r = m ∧ (∀ j, (p j).rest = []) ∧
    (∀ σ : Equiv.Perm (Fin r), (∀ j, (p (σ j)).len = (p j).len) → σ = 1) ∧
    ∃ (O : Order n r (Fin m)) (h : O.legal S.F) (hr : 3 ≤ r),
      (O.instantiate h₅ hr S h).legs = (fun j => (p j).start) ∧
      ∀ D : Order n r (Fin m), (∀ j, Copy (S.leg (D.lab j)) (p j).start
          (D.symm (D.lab j)) (D.rev (D.lab j))) → D.lab = O.lab := by
  simpa only [Fintype.card_fin] using
    S.recovery_from_launch h₅ (by simpa using hm) hK ht p hphys
      (fun i j h => (S.F i).launch_of_base h₅ hK (S.pos i) (hphys j)
        ((htest i _ ⟨hphys j,by rw [Selection.copy,hf] at h; exact h⟩).to_base
          h₅ hK (S.pos i) (hphys j)))
      (fun j => canonical_available h₅ (hp j)) hj hs (by simpa using hc)

end Polygon.Transfer.Shear.Core.Layout

