import Polygon.OrbitSquareWeightLimit
import Polygon.OrbitSquareRayTaylor
import Polygon.OrbitSquareProject
import Polygon.OrbitSquarePhysical

/-! # Extracting a cluster row from the weighted limits -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Transfer OrbitMark Filter Topology Square
variable {R : Body} {i : ℕ} {hR : Regular 4 R}
    {ι : Type} [Fintype ι] {G : Params → ℝ} {s : Square.Row}

lemma jet_test {f : Slice → ℝ} (hf : ContDiffAt ℝ (4:ℕ) f 0)
    (hl : Test f G) : Test (Wave.jet 4 f) G := by
  intro x
  have h := (hl x).sub (jet_limit hf x)
  change Tendsto (fun t => f (paths x t) / t^4 -
    (f (paths x t) - Wave.jet 4 f (paths x t)) / t^4) _ _ at h
  simpa only [sub_div,sub_sub_cancel,sub_zero] using h

theorem splitting_project (A : Invariants 4 ι) (hi : Doublet R i)
    (hl : Test (splitting (by decide) hR i) G)
    (hs : s 0 = 0 ∧ s 1 = 0)
    (hg : ∃ c, ∀ x : Params, x 0 = 0 → G x = high s x + c * w x ^ 2) :
    A.presentationMap.project (Wave.jet 4 (splitting (by decide) hR i)) = rowEquiv A s := by
  let f := splitting (by decide) hR i
  have hf : ContDiffAt ℝ (4:ℕ) f 0 :=
    (smooth_splitting (Tail.marked_estimates (by decide) hR) i hi).of_le (WithTop.coe_le_coe.mpr le_top)
  have hj (g : DihedralGroup 4) (x : Slice) :
      Wave.jet 4 f (action 4 g x) = Wave.jet 4 f x := by
    rw [Transfer.along hf,Transfer.along hf]
    apply congrArg (Transfer.extract 4)
    funext t
    simp only [Function.comp_apply,Wave.line_apply, ← map_smul, f, splitting, roots,
      ← eigen_congr (body_congr (by decide) hR (t • x) g)]
  have hz : Wave.jet 4 f 0 = 0 := by
    have h₀ : f 0 = 0 := by
      simp [f,splitting,roots_origin,(hi (i+1)).mpr (Or.inr rfl)]
    rw [Transfer.along hf,show f ∘ Wave.line (0 : Slice) = 0 by
      funext t
      simpa [Wave.line_apply] using h₀, map_zero]
  rw [Physical.project_split hR A hi]
  exact project A (generates _ (jet_mem f) hj) hz (jet_test hf hl) hs hg

end Polygon.OrbitFactor.Quad.Weighted
