import Polygon.OrbitArmInterceptLabels

/-! # Exhaustive physical routes with the same labels as the derivative -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing Axis Filter Topology
variable {n m k r : ℕ} [NeZero n] {K : Body} {W : Bool → Word ↥(space n)}
  (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hK : Regular n K)
  (H : ∀ c, Realized c (W c)) (T : Layout n m)

open Billiard

lemma from_short (i : Fin m) {a : ℕ} (ha : 0 < a)
    (hi : (labels h₅ h₆ hK H T i).isolated a)
    {M : Leg n} (hm : Trajectory K M 0) (hc : (labels h₅ h₆ hK H T i).copies a M) :
    (labels h₅ h₆ hK H T i).FromShort K a M := by
  let D := labels h₅ h₆ hK H T i
  have hh : (canonical h₅).edgePictures.copies (T.target i) (2*n*a) M := hc
  have he := (canonical h₅).edgePictures.copy_square hh
  rw [(T.matched i).value a] at he
  have hd := (D.fits _ ha).square h₅ D.winding
  have hsq : M.length 0 ^ 2 = D.len a ^ 2 := he.trans hd.symm
  have hl := (D.root h₅ a).1
  have hl' : M.length 0 = D.len a :=
    (sq_eq_sq₀ (show 0 ≤ M.length 0 from norm_nonneg _) hl.le).mp hsq
  have hx := (signed_coords h₅ ha D.positive hl hd).1
  have hu : (T.target i).x = dx (D.angleAt a) (D.len a) := (T.matched i).1.trans hx
  have hp := (Piece.single_len M).trans hl'
  have hs := Atlas.isolated_bearing (D:=canonical h₅) (a:=2*n*a) hl hp hu
    (hi _ hh.1 hp)
  apply D.short_test (cutTable h₅ hK) h₅ hK ha hm hl'
  exact bearing_index ⟨InnerProductGeometry.angle_nonneg ..,InnerProductGeometry.angle_le_pi ..⟩
    (shiftAngle_range h₅ ha D.positive D.chord) hs.2

variable (S : Selection n (canonical h₅).available (Fin m))
    (hf : S.F = labels h₅ h₆ hK H T)

include hf

theorem checked : S.checked := by
  intro i
  rw [Selection.leg,hf]
  exact ((labels h₅ h₆ hK H T i).physical h₅ hK (S.pos i)).mp
    (labels_trajectory h₅ h₆ hK H T i (S.pos i))

theorem launch (i : Fin m) {M : Leg n} (hm : Trajectory K M 0) (hc : S.copy i M) :
    ∃ g s, Launch h₅ (S.leg i) M g s := by
  have hi := S.iso i
  rw [Selection.copy,hf] at hc
  rw [hf] at hi
  have hu := from_short h₅ h₆ hK H T i (S.pos i) hi hm hc
  have ht : (S.F i).FromShort K (S.a i) M := by rw [hf];exact hu
  exact (S.F i).launch_of_base h₅ hK (S.pos i) hm (ht.to_base h₅ hK (S.pos i) hm)

section
variable [NeZero r]

theorem recovery (hm : 3 ≤ m) (p : Fin r → Piece n)
    (hp : ∀ j, ∀ q ∈ (p j).start :: (p j).rest, Trajectory K q 0)
    (hj : ∀ j, (p (j-1)).finish = (p j).start.start)
    (hs : ∑ i, S.length i = ∑ j, (p j).len) (hc : r ≤ m) :
    r = m ∧ (∀ j, (p j).rest = []) ∧
    (∀ σ : Equiv.Perm (Fin r), (∀ j, (p (σ j)).len = (p j).len) → σ = 1) ∧
    ∃ (O : Order n r (Fin m)) (h : O.legal S.F) (hr : 3 ≤ r),
      (O.instantiate h₅ hr S h).legs = (fun j => (p j).start) ∧
      ∀ D : Order n r (Fin m), (∀ j, Copy (S.leg (D.lab j)) (p j).start
          (D.symm (D.lab j)) (D.rev (D.lab j))) → D.lab = O.lab := by
  have ht := checked h₅ h₆ hK H T S hf
  simpa only [Fintype.card_fin] using
    S.recovery_from_launch h₅ (by simpa using hm) hK ht p
      (fun j => hp j _ (List.mem_cons_self ..))
      (fun i j h => launch h₅ h₆ hK H T S hf i (hp j _ (List.mem_cons_self ..)) h)
      (fun j => physical_piece h₅ hK (P:=p j) (fun q hq => Or.inr (hp j q hq)))
      hj hs (by simpa using hc)

end

variable [NeZero m]

theorem routes (O : Fin k → Order n m (Fin m)) (hm : 3 ≤ m) (hc : Complete S.F O) :
    Routes hK h₅ S O := by
  refine ⟨eventually_all.mpr fun i => (O i).stable h₅ hK
    (checked h₅ h₆ hK H T S hf),?_,?_⟩
  · intro r inst p hp hj hs
    by_contra! h
    exact h.ne (recovery h₅ h₆ hK H T S hf hm p hp hj hs h.le).1
  · intro p hp hj hs
    obtain ⟨_,hr,hs',D,hl,_,hd,_⟩ := recovery h₅ h₆ hK H T S hf hm p hp hj hs le_rfl
    obtain ⟨i,rfl⟩ := hc.2 D hl
    exact ⟨hr,hs',i,hd⟩

end Polygon.Transfer.Shear.Core.Arms
