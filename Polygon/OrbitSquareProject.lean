import Polygon.OrbitLowReal
import Polygon.TailMarked

/-! # The physical discriminant is fixed under Reynolds averaging -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Physical
open OrbitMark Transfer Low
variable {R : Body} {ι : Type} [Fintype ι]

lemma project_split (hR : Regular 4 R) (A : Invariants 4 ι) {i : ℕ} (hi : Doublet R i) :
    A.presentationMap.project (Wave.jet 4 (splitting (by decide) hR i)) =
      A.projection.project (Wave.jet 4 (splitting (by decide) hR i)) := by
  have hf : ContDiffAt ℝ (4:ℕ) (splitting (by decide) hR i) 0 :=
    (smooth_splitting (Tail.marked_estimates (by decide) hR) i hi).of_le (WithTop.coe_le_coe.mpr le_top)
  rw [A.presentationMap_project, LinearMap.comp_apply]
  apply congrArg A.projection.project
  apply reynolds_fixed (V:=↥(space 4)) (G:=DihedralGroup 4) (OrbitMark.action 4)
  intro g x
  rw [Transfer.along hf,Transfer.along hf]
  apply congrArg (Transfer.extract 4)
  funext t
  simp only [Function.comp_apply,Wave.line_apply, ← map_smul, splitting, roots,
    ← eigen_congr (body_congr (by decide) hR (t • x) g)]

end Polygon.OrbitFactor.Quad.Physical
