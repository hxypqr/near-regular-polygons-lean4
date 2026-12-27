import Polygon.OrbitSpatialSupportProduct
import Polygon.OrbitSpatialSupportKernel

/-! # The additional projections leave the closed spatial integral unchanged -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

theorem closed_product (b : HilbertBasis ι ℂ Ambient)
    (X P : Fin (m+1) → Op) (hm : 1 ≤ m)
    (hx : ∀ i, IntegralOp (X i)) (hp : IntegralOp (P 0 * X 0))
    (ha : ∀ i : Fin m, X i.castSucc * P i.succ = X i.castSucc)
    (hc : X (Fin.last m) * P 0 = X (Fin.last m)) :
    spatialTrace b (List.ofFn fun i => P i * X i).prod =
      spatialTrace b (List.ofFn X).prod := by
  rw [open_product X P ha]
  cases m with
  | zero => omega
  | succ m =>
    let tail : Fin (m+1) → Op := fun i => X i.succ
    have ht : IntegralOp (List.ofFn tail).prod := by
      refine integral_prod ?_ (by simp)
      intro A hA
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hA
      exact hx _
    have hl := last_product (A:=P 0) tail hc
    rw [List.ofFn_succ,List.prod_cons,← mul_assoc]
    change spatialTrace b (P 0 * X 0 * (List.ofFn tail).prod) =
      spatialTrace b (X 0 * (List.ofFn tail).prod)
    rw [hp.exchange b ht,(hx 0).exchange b ht,← mul_assoc,hl]

end Polygon.Transfer.NormalForm.Sectors.Angular

