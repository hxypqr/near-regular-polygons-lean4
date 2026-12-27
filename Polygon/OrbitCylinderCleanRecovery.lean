import Polygon.OrbitCylinderTrimmed
import Polygon.OrbitCylinderReduced
import Polygon.OrbitCylinderPhysicalRecovery

/-! # Physical circuits from the reduced representatives of the nested words -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Layout
open OrbitMark Axis Billiard Spelling Filter Topology
variable {n m r : ℕ} [NeZero n] {K : Body}
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (S : Selection n (canonical h₅).available (Fin m))

def cleaned (i : Fin m) := (T.sample h₅ h₆ i).trimmed

def Witnesses := ∀ i, ∃ M : Leg n, Through M 0 ∧
  trim ((T.sample h₅ h₆ i).leg (S.a i)) = trim M

theorem checked_iff (hK : Regular n K) (hf : S.F = T.cleaned h₅ h₆) :
    S.checked ↔ T.Witnesses h₅ h₆ S := by
  unfold Selection.checked Selection.leg
  rw [hf]
  exact forall_congr' fun i => Spelling.test_iff (regular (by omega) hK) _

theorem short_launch (H : CutTable n K) (hK : Regular n K)
    (hf : S.F = T.cleaned h₅ h₆) (i : Fin m) {M : Leg n} (hm : Trajectory K M 0)
    (hc : S.copy i M) :
    ∃ g s, Launch h₅ (S.leg i) M g s := by
  have hi := S.iso i
  rw [Selection.copy,hf] at hc
  rw [hf,cleaned,Label.trimmed_isolated] at hi
  have hu := T.every_test h₅ h₆ H hK i (S.pos i) hi (M:=M) ⟨hm,hc⟩
  have ht : (S.F i).FromShort K (S.a i) M := by rw [hf];exact hu
  exact (S.F i).launch_of_base h₅ hK (S.pos i) hm (ht.to_base h₅ hK (S.pos i) hm)

variable [NeZero r]

theorem clean_recovery (H : CutTable n K) (hf : S.F = T.cleaned h₅ h₆) (hm : 3 ≤ m) (hK : Regular n K)
    (hw : T.Witnesses h₅ h₆ S) (p : Fin r → Piece n)
    (hp : ∀ j, ∀ q ∈ (p j).start :: (p j).rest, Trajectory K q 0)
    (hj : ∀ j, (p (j-1)).finish = (p j).start.start)
    (hs : ∑ i, S.length i = ∑ j, (p j).len) (hc : r ≤ m) :
    r = m ∧ (∀ j, (p j).rest = []) ∧
    (∀ σ : Equiv.Perm (Fin r), (∀ j, (p (σ j)).len = (p j).len) → σ = 1) ∧
    ∃ (O : Order n r (Fin m)) (h : O.legal S.F) (hr : 3 ≤ r),
      (O.instantiate h₅ hr S h).legs = (fun j => (p j).start) ∧
      ∀ D : Order n r (Fin m), (∀ j, Copy (S.leg (D.lab j)) (p j).start
          (D.symm (D.lab j)) (D.rev (D.lab j))) → D.lab = O.lab := by
  have ht := (T.checked_iff h₅ h₆ S hK hf).mpr hw
  simpa only [Fintype.card_fin] using
    S.recovery_from_launch h₅ (by simpa using hm) hK ht p
      (fun j => hp j _ (List.mem_cons_self ..))
      (fun i j h => T.short_launch h₅ h₆ S H hK hf i (hp j _ (List.mem_cons_self ..)) h)
      (fun j => canonical_physical h₅ hK (H.recut h₅) (P:=p j)
        (fun q hq => Or.inr (hp j q hq))) hj hs (by simpa using hc)

end Polygon.Transfer.Shear.Core.Layout

