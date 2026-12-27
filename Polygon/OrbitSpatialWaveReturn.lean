import Polygon.OrbitSpatialTerminalPair

/-! # The physical order of the adjoint passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CutOrder
open Hexagon.Packet.Spectral ContinuousLinearMap Angular

def returnList (l : List Op) : List Op := l.reverse.map fun A => adjoint A

lemma return_mul (A B : Op) : adjoint (A*B) = adjoint B * adjoint A :=
  adjoint_comp A B

lemma return_prod (l : List Op) : (returnList l).prod = adjoint l.prod := by
  induction l with
  | nil => simp [returnList]
  | cons A l ih =>
    rw [returnList,List.reverse_cons,List.map_append,List.prod_append,List.prod_cons,return_mul]
    rw [returnList] at ih
    rw [ih]
    simp

lemma return_norm {M : ℝ} {l : List Op} (hb : ∀ A ∈ l, ‖A‖ ≤ M) :
    ∀ B ∈ returnList l, ‖B‖ ≤ M := by
  intro B hB
  obtain ⟨A,hA,rfl⟩ := List.mem_map.mp hB
  rw [adjoint.norm_map]
  exact hb A (List.mem_reverse.mp hA)

lemma return_length (l : List Op) : (returnList l).length = l.length := by
  simp [returnList]

end Polygon.Transfer.NormalForm.Sectors.CutOrder
