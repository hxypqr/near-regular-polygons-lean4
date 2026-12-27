import Polygon.OrbitCylinderCleanRecovery

/-! # Exhaustiveness of the enumerated circuits on actual trajectories -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open OrbitMark Billiard Axis Filter Topology
variable {n m k : ℕ} [NeZero n] [NeZero m] {K : Body} {A : Piece n → Prop}

structure Routes (hK : Regular n K) (h₅ : 5 ≤ n) (S : Selection n A (Fin m))
    (O : Fin k → Order n m (Fin m)) : Prop where
  stable : ∀ᶠ x in 𝓝 (0 : space n), ∀ i j,
    Trajectory (OrbitFactor.body (show 3 ≤ n by omega) hK x)
      ((O i).legs h₅ S j) x
  no_shorter : ∀ {r : ℕ} [NeZero r] (p : Fin r → Piece n),
    (∀ j, ∀ q ∈ (p j).start :: (p j).rest, Trajectory K q 0) →
    (∀ j, (p (j-1)).finish = (p j).start.start) →
    ∑ i, S.length i = ∑ j, (p j).len → m ≤ r
  exhaustive : ∀ p : Fin m → Piece n,
    (∀ j, ∀ q ∈ (p j).start :: (p j).rest, Trajectory K q 0) →
    (∀ j, (p (j-1)).finish = (p j).start.start) →
    ∑ i, S.length i = ∑ j, (p j).len →
      (∀ j, (p j).rest = []) ∧
      (∀ σ : Equiv.Perm (Fin m), (∀ j, (p (σ j)).len = (p j).len) → σ = 1) ∧
      ∃ i, (O i).legs h₅ S = fun j => (p j).start

namespace Layout
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)
    (S : Selection n (canonical h₅).available (Fin m))
    (O : Fin k → Order n m (Fin m))

theorem routes (H : CutTable n K) (hf : S.F = T.cleaned h₅ h₆) (hm : 3 ≤ m)
    (hK : Regular n K) (hw : T.Witnesses h₅ h₆ S) (hc : Complete S.F O) :
    Routes hK h₅ S O := by
  refine ⟨eventually_all.mpr fun i => (O i).stable h₅ hK
    ((T.checked_iff h₅ h₆ S hK hf).mpr hw),?_,?_⟩
  · intro r inst p hp hj hs
    by_contra! h
    exact h.ne (T.clean_recovery h₅ h₆ S H hf hm hK hw p hp hj hs h.le).1
  · intro p hp hj hs
    obtain ⟨_,hr,hs',D,hl,_,hd,_⟩ := T.clean_recovery h₅ h₆ S H hf hm hK hw p hp hj hs le_rfl
    obtain ⟨i,rfl⟩ := hc.2 D hl
    exact ⟨hr,hs',i,hd⟩

end Layout
end Polygon.Transfer.Shear.Core

