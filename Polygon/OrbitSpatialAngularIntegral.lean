import Polygon.OrbitSpatialSlotFactors
import Polygon.OrbitSpatialAngularRotate

/-! # Cyclic exchange for sector kernels before there are any uniform strip bounds -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

def IntegralOp (A : Op) := ∃ k, Controlled k ∧ Acts k A

lemma IntegralOp.mul (ha : IntegralOp A) (hb : IntegralOp B) : IntegralOp (A*B) := by
  obtain ⟨k,hk,ha⟩ := ha
  obtain ⟨l,hl,hb⟩ := hb
  exact ⟨_,hk.mul hl,Acts.mul hk hl ha hb⟩

lemma integral_prod (hu : ∀ A ∈ u, IntegralOp A) (he : u ≠ []) : IntegralOp u.prod := by
  induction u with
  | nil => exact (he rfl).elim
  | cons a u ih =>
    have ha := hu a (by simp)
    by_cases hh : u = []
    · simpa [hh] using ha
    exact ha.mul (ih (fun B hb => hu B (by simp [hb])) hh)

lemma integral_exchange (b : HilbertBasis ι ℂ Ambient) {v : List Op}
    (H : ∀ X ∈ u ++ v, IntegralOp X) :
    spatialTrace b (u ++ v).prod = spatialTrace b (v ++ u).prod := by
  by_cases hu : u = []
  · simp [hu]
  by_cases hv : v = []
  · simp [hv]
  obtain ⟨k,hk,ha⟩ := integral_prod (fun X hx => H X (List.mem_append_left _ hx)) hu
  obtain ⟨l,hl,hb⟩ := integral_prod (fun X hx => H X (List.mem_append_right _ hx)) hv
  rw [List.prod_append,List.prod_append,spatialTrace,spatialTrace,
    (Acts.trace hk hl ha hb b).tsum_eq,(Acts.trace hl hk hb ha b).tsum_eq,hk.swap hl]

theorem integral_rotate (b : HilbertBasis ι ℂ Ambient)
    (H : ∀ X ∈ u, IntegralOp X) (k : ℕ) :
    spatialTrace b u.prod = spatialTrace b (u.rotate k).prod := by
  rw [List.rotate_eq_drop_append_take_mod]
  have hh : ∀ X ∈ u.take (k % u.length) ++ u.drop (k % u.length), IntegralOp X := by
    simpa only [List.take_append_drop] using H
  simpa only [List.take_append_drop] using integral_exchange b hh

end Polygon.Transfer.NormalForm.Sectors.Angular

