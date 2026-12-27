import Polygon.OrbitSpatialAngularIntegral

/-! # Absorbing successive support projections in a noncommutative product -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

lemma open_product (X P : Fin (m+1) → Op)
    (ha : ∀ i : Fin m, X i.castSucc * P i.succ = X i.castSucc) :
    (List.ofFn fun i => P i * X i).prod = P 0 * (List.ofFn X).prod := by
  induction m with
  | zero => simp [List.ofFn_succ]
  | succ m ih =>
    have ht : (List.ofFn fun i : Fin (m+1) => P i.succ * X i.succ).prod =
        P (Fin.succ 0) * (List.ofFn fun i : Fin (m+1) => X i.succ).prod :=
      ih (fun i => X i.succ) (fun i => P i.succ) (fun i => ha i.succ)
    have h₀ : X 0 * P (Fin.succ 0) = X 0 := ha 0
    conv_lhs => rw [List.ofFn_succ,List.prod_cons,ht]
    conv_rhs => rw [List.ofFn_succ,List.prod_cons]
    rw [mul_assoc,← mul_assoc (X 0),h₀]

lemma last_product (X : Fin (m+1) → Op) (ha : X (Fin.last m) * A = X (Fin.last m)) :
    (List.ofFn X).prod * A = (List.ofFn X).prod := by
  induction m with
  | zero => simpa [List.ofFn_succ] using ha
  | succ m ih =>
    rw [List.ofFn_succ,List.prod_cons,mul_assoc]
    exact congrArg (X 0 * ·) (ih (fun i => X i.succ) ha)

end Polygon.Transfer.NormalForm.Sectors.Angular

