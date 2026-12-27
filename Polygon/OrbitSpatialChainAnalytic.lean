import Polygon.OrbitSpatialChainMorse

/-! # Analyticity and local invertibility at the transverse critical point -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain
open Finset Real Filter Topology
open scoped ContDiff
variable {k : ℕ} {g p : Edges k}

private lemma pad_an (i : Fin (k+1)) : ContDiff ℝ ω (fun z : Heights k => pad z i) := by
  cases i using Fin.lastCases <;> simp [pad] <;> fun_prop

private lemma jump_an (i : Fin (k+1)) : ContDiff ℝ ω (fun z : Heights k => jump z i) := by
  cases i using Fin.cases with
  | zero => simpa only [jump,Fin.cons_zero] using (pad_an (0:Fin (k+1)))
  | succ i =>
    simp only [jump,Fin.cons_succ]
    exact (pad_an i.succ).sub (by fun_prop)

variable (hg : ∀ i, 0 < g i) (hp : ∀ i, 0 < p i)
include hg hp

theorem morse_analytic : ContDiffAt ℝ ω (morse g p) 0 := by
  let D := resistance g p
  have hd := resistance_pos hg hp 0
  have hD (i) : ContDiffAt ℝ ω (fun z => D z i) 0 := by
    have ha := hg i
    exact ((((contDiffAt_const.add ((jump_an i).pow 2).contDiffAt).sqrt
      (by dsimp; positivity)).add contDiffAt_const).div_const _)
  have hc (i) : ContDiffAt ℝ ω (fun z => cum (D z) i) 0 :=
    ContDiffAt.sum fun j _ => hD j
  rw [contDiffAt_pi]
  intro i
  have hv : ContDiffAt ℝ ω (fun z => √(pivot (D z) i)) 0 :=
    ((hc i.succ).div ((hc i.castSucc).mul (hD i.succ))
      (mul_pos (cum_pos hd _) (hd _)).ne').sqrt (pivot_pos hd i).ne'
  exact hv.mul ((by fun_prop : ContDiffAt ℝ ω (fun z : Heights k => z i) 0).sub
    (((hc i.castSucc).div (hc i.succ) (cum_pos hd _).ne').mul (pad_an i.succ).contDiffAt))

theorem det_pos : 0 < (fderiv ℝ (morse g p) 0).det := by
  rw [morse_det hg hp]
  have h (i) := div_pos (hg i) (hp i)
  exact sqrt_pos.mpr (div_pos (sum_pos (fun i _ => h i) univ_nonempty)
    (prod_pos (fun i _ => h i)))

end Polygon.Transfer.NormalForm.Sectors.Chain

