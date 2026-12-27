import Polygon.OrbitSpatialExactChart
import Polygon.OrbitWordParamFamily

/-! # Linearity of the volume-preserving longitudinal coordinates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
open scoped ContDiff
variable {k : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

lemma coordinates_linear (k : ℕ) :
    ∃ e : Variables k ≃L[ℝ] (ℝ × ℝ) × V k, ⇑e = coordinates k := by
  let e : Variables k ≃ₗ[ℝ] (ℝ × ℝ) × V k :=
    { (coordinates k).toEquiv with
      map_add' := by
        rintro ⟨⟨u,p⟩,z⟩ ⟨⟨u',p'⟩,z'⟩
        simp only [Prod.mk_add_mk]
        refine Prod.ext rfl ?_
        change diagonal k _ = diagonal k _ + diagonal k _
        rw [← map_add]
        apply congrArg
        funext i
        rcases i with i | i | i
        · rfl
        · exact congrFun (map_add (gaps k) u u') i.succ
        · exact congrFun (map_add (offsets k) p p') i.succ
      map_smul' := by
        rintro r ⟨⟨u,p⟩,z⟩
        change coordinates k ((r • u,r • p),r • z) = r • coordinates k ((u,p),z)
        rw [coordinates_apply,coordinates_apply]
        refine Prod.ext rfl ?_
        change diagonal k _ = r • diagonal k _
        rw [← map_smul]
        apply congrArg
        funext i
        rcases i with i | i | i
        · rfl
        · exact congrFun (map_smul (gaps k) r u) i.succ
        · exact congrFun (map_smul (offsets k) r p) i.succ }
  exact ⟨e.toContinuousLinearEquiv,rfl⟩

end Polygon.Transfer.NormalForm.Sectors.Longitudinal

