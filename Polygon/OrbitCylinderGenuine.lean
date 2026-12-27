import Polygon.OrbitCylinderMarkedLaunch
import Polygon.OrbitCylinderRoutes

/-! # Exhaustive routing for the independently constructed physical labels -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Layout
open OrbitMark Axis Billiard Filter Topology
variable {n m r k : ℕ} [NeZero n] {K : Body}
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (H : CutTable n K) (hK : Regular n K) (J : ∀ i, (T.sample h₅ h₆ i).Marked K)
    (S : Selection n (canonical h₅).available (Fin m))

def genuine (i : Fin m) := ((J i).replace H h₅ hK).assign

theorem genuine_first (i : Fin m) : (T.genuine h₅ h₆ H hK J i).First :=
  (J i).first H h₅ hK
    ((T.rowMotion (canonical h₅).edgePictures h₅ h₆ (canonical_reflects h₅) i).toFirst h₅)

theorem genuine_checked (hf : S.F = T.genuine h₅ h₆ H hK J) : S.checked := by
  intro i
  rw [Selection.leg,hf]
  exact ((T.genuine h₅ h₆ H hK J i).physical h₅ hK (S.pos i)).mp
    ((J i).trajectory H h₅ hK (S.pos i))

theorem genuine_launch (hf : S.F = T.genuine h₅ h₆ H hK J) (i : Fin m)
    {M : Leg n} (hm : Trajectory K M 0) (hc : S.copy i M) :
    ∃ g s, Launch h₅ (S.leg i) M g s := by
  have hi := S.iso i
  rw [Selection.copy,hf] at hc
  rw [hf,genuine,Label.Replacement.isolated _ _ (S.pos i)] at hi
  have hu := T.every_test h₅ h₆ H hK i (S.pos i) hi (M:=M) ⟨hm,hc⟩
  have ht : (S.F i).FromShort K (S.a i) M := by rw [hf];exact hu
  exact (S.F i).launch_of_base h₅ hK (S.pos i) hm (ht.to_base h₅ hK (S.pos i) hm)

section
variable [NeZero r]

theorem genuine_recovery (hf : S.F = T.genuine h₅ h₆ H hK J) (hm : 3 ≤ m) (p : Fin r → Piece n)
    (hp : ∀ j, ∀ q ∈ (p j).start :: (p j).rest, Trajectory K q 0)
    (hj : ∀ j, (p (j-1)).finish = (p j).start.start)
    (hs : ∑ i, S.length i = ∑ j, (p j).len) (hc : r ≤ m) :
    r = m ∧ (∀ j, (p j).rest = []) ∧
    (∀ σ : Equiv.Perm (Fin r), (∀ j, (p (σ j)).len = (p j).len) → σ = 1) ∧
    ∃ (O : Order n r (Fin m)) (h : O.legal S.F) (hr : 3 ≤ r),
      (O.instantiate h₅ hr S h).legs = (fun j => (p j).start) ∧
      ∀ D : Order n r (Fin m), (∀ j, Copy (S.leg (D.lab j)) (p j).start
          (D.symm (D.lab j)) (D.rev (D.lab j))) → D.lab = O.lab := by
  have ht := T.genuine_checked h₅ h₆ H hK J S hf
  simpa only [Fintype.card_fin] using
    S.recovery_from_launch h₅ (by simpa using hm) hK ht p
      (fun j => hp j _ (List.mem_cons_self ..))
      (fun i j h => T.genuine_launch h₅ h₆ H hK J S hf i (hp j _ (List.mem_cons_self ..)) h)
      (fun j => canonical_physical h₅ hK (H.recut h₅) (P:=p j)
        (fun q hq => Or.inr (hp j q hq))) hj hs (by simpa using hc)

end

variable [NeZero m] (O : Fin k → Order n m (Fin m))

theorem genuine_routes (hf : S.F = T.genuine h₅ h₆ H hK J) (hm : 3 ≤ m)
    (hc : Complete S.F O) :
    Routes hK h₅ S O := by
  refine ⟨eventually_all.mpr fun i => (O i).stable h₅ hK
    (T.genuine_checked h₅ h₆ H hK J S hf),?_,?_⟩
  · intro r inst p hp hj hs
    by_contra! h
    exact h.ne (T.genuine_recovery h₅ h₆ H hK J S hf hm p hp hj hs h.le).1
  · intro p hp hj hs
    obtain ⟨_,hr,hs',D,hl,_,hd,_⟩ := T.genuine_recovery h₅ h₆ H hK J S hf hm p hp hj hs le_rfl
    obtain ⟨i,rfl⟩ := hc.2 D hl
    exact ⟨hr,hs',i,hd⟩

end Polygon.Transfer.Shear.Core.Layout

