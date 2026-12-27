import Polygon.OrbitSpatialAngularClipped

/-! # Cyclic reindexing of operator words with finite quadratic bounds -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

def QuadraticBound (u : List Op) := ∀ A ∈ u, ∃ M, Square A M

lemma QuadraticBound.prod (H : QuadraticBound u) (hu : u ≠ []) : ∃ M, Square u.prod M := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons X xs =>
    obtain ⟨M,hm⟩ := H X (by simp)
    exact ⟨_,hm.right xs.prod⟩

lemma trace_append (b : HilbertBasis ι ℂ Ambient) {v : List Op}
    (H : QuadraticBound (u ++ v)) :
    spatialTrace b (u ++ v).prod = spatialTrace b (v ++ u).prod := by
  by_cases hu : u = []
  · simp [hu]
  by_cases hv : v = []
  · simp [hv]
  have hl : QuadraticBound u := fun X hx => H X (List.mem_append_left _ hx)
  have hr : QuadraticBound v := fun X hx => H X (List.mem_append_right _ hx)
  rw [List.prod_append,List.prod_append]
  exact hl.prod hu |>.choose_spec |>.exchange (hr.prod hv).choose_spec b b

lemma trace_rotate (b : HilbertBasis ι ℂ Ambient) (H : QuadraticBound u) (n : ℕ) :
    spatialTrace b u.prod = spatialTrace b (u.rotate n).prod := by
  rw [List.rotate_eq_drop_append_take_mod]
  have hh : QuadraticBound (u.take (n % u.length) ++ u.drop (n % u.length)) := by
    simpa only [List.take_append_drop] using H
  simpa only [List.take_append_drop] using trace_append b hh

lemma rotate_factors (X : Fin (m+1) → Op) (i : Fin (m+1)) :
    (List.ofFn X).rotate i.val = List.ofFn (fun j => X (i+j)) := by
  apply List.ext_getElem
  · simp
  intro k hk hk'
  rw [List.getElem_rotate,List.getElem_ofFn,List.getElem_ofFn]
  congr 1
  apply Fin.ext
  simp [Fin.val_add,Nat.add_comm]

end Polygon.Transfer.NormalForm.Sectors.Angular
