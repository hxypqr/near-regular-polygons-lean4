import Polygon.OrbitSpatialChainEnergy

/-! # Jacobian of the nonlinear transverse transformation

At zero height the varying resistances contribute only their values.
The derivative is upper triangular. The product of the squared pivots
telescopes, regardless of the number of intermediate direct steps. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain
open Finset Real Filter Topology
open scoped ContDiff
variable {k : ℕ}

variable {d : Edges k} {D : Heights k → Edges k}

theorem pivot_product (hd : ∀ i, 0 < d i) :
    ∏ i, pivot d i = (∑ i, d i) / (∏ i, d i) := by
  have he := (Fin.prod_univ_succ (cum d)).symm.trans (Fin.prod_univ_castSucc (cum d))
  rw [cum_zero,cum_last] at he
  simp only [pivot,prod_div_distrib,prod_mul_distrib]
  rw [Fin.prod_univ_succ d]
  have h₀ := hd 0
  have h₁ := prod_pos (s:=univ) (fun i _ => cum_pos hd (Fin.castSucc i))
  have h₂ := prod_pos (s:=univ) (fun i _ => hd (Fin.succ i))
  field_simp
  linarith only [he]

lemma pad_smooth (i : Fin (k+1)) : ContDiff ℝ ∞ (fun z : Heights k => pad z i) := by
  cases i using Fin.lastCases <;> simp [pad] <;> fun_prop

lemma pad_zero (i : Fin (k+1)) : pad (0:Heights k) i = 0 := by
  cases i using Fin.lastCases <;> simp [pad]

lemma pad_smul (z : Heights k) (i : Fin (k+1)) (t : ℝ) :
    pad (t • z) i = t * pad z i := by
  cases i using Fin.lastCases <;> simp [pad]

lemma pad_single (i : Fin (k+1)) (j : Fin k) (h : j.val < i.val) :
    pad (Pi.single j 1) i = 0 := by
  cases i using Fin.lastCases with
  | last => simp [pad]
  | cast i =>
    have hn : i ≠ j := (show j < i from h).ne'
    simp [pad,hn]

def changeHeight (D : Heights k → Edges k) (z : Heights k) := rotate (D z) z

variable (hD : ∀ i, ContDiffAt ℝ ∞ (fun z => D z i) 0) (hp : ∀ i, 0 < D 0 i)

include hD in
lemma cum_smooth (i : Fin (k+1)) : ContDiffAt ℝ ∞ (fun z => cum (D z) i) 0 :=
  ContDiffAt.sum fun j _ => hD j

include hD hp in
lemma pivot_smooth (i : Fin k) : ContDiffAt ℝ ∞ (fun z => √(pivot (D z) i)) 0 :=
  ((cum_smooth hD i.succ).div ((cum_smooth hD i.castSucc).mul (hD i.succ))
    (mul_pos (cum_pos hp _) (hp _)).ne').sqrt (pivot_pos hp i).ne'

include hD hp in
lemma rotate_smooth (v : Heights k) (i : Fin k) :
    ContDiffAt ℝ ∞ (fun z => rotate (D z) v i) 0 :=
  (pivot_smooth hD hp i).mul (contDiffAt_const.sub
    (((cum_smooth hD i.castSucc).div (cum_smooth hD i.succ)
      (cum_pos hp _).ne').mul contDiffAt_const))

include hD hp in
lemma change_smooth : ContDiffAt ℝ ∞ (changeHeight D) 0 := by
  rw [contDiffAt_pi]
  intro i
  exact (pivot_smooth hD hp i).mul ((by fun_prop :
    ContDiffAt ℝ ∞ (fun z : Heights k => z i) 0).sub
      (((cum_smooth hD i.castSucc).div (cum_smooth hD i.succ)
        (cum_pos hp _).ne').mul (pad_smooth i.succ).contDiffAt))

include hD hp in
theorem change_derivative (v : Heights k) :
    fderiv ℝ (changeHeight D) 0 v = rotate (D 0) v := by
  have he : HasFDerivAt (changeHeight D) (fderiv ℝ (changeHeight D) 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact ((change_smooth hD hp).differentiableAt (by simp)).hasFDerivAt
  have hd := he.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const v)
  rw [one_smul] at hd
  apply hd.unique
  rw [hasDerivAt_pi]
  intro i
  have hu : DifferentiableAt ℝ (fun t : ℝ => rotate (D (t • v)) v i) 0 :=
    (show DifferentiableAt ℝ (fun z => rotate (D z) v i) ((0:ℝ) • v) from by
      rw [zero_smul]; exact (rotate_smooth hD hp v i).differentiableAt (by simp)).comp (f:=fun t : ℝ => t • v) (0:ℝ) (by fun_prop)
  have hf : (fun t : ℝ => changeHeight D (t • v) i) =
      fun t : ℝ => t * rotate (D (t • v)) v i := by
    ext t
    rw [changeHeight,rotate,rotate,pad_smul,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [Function.comp_apply]
  rw [hf]
  simpa using! (hasDerivAt_id' (0:ℝ)).mul hu.hasDerivAt

include hD hp in
theorem jacobian :
    (fderiv ℝ (changeHeight D) 0).det = √((∑ i, D 0 i)/(∏ i, D 0 i)) := by
  let A := Matrix.of fun i j : Fin k => rotate (D 0) (Pi.single j 1) i
  have he : LinearMap.toMatrix' (fderiv ℝ (changeHeight D) 0).toLinearMap = A := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (change_derivative hD hp (Pi.single j 1)) i
  have ht : A.BlockTriangular id := by
    intro i j h
    change j < i at h
    have hn : j.val < i.succ.val := by rw [Fin.val_succ];exact Nat.lt_succ_of_lt h
    simp [A,rotate,pad_single _ _ hn,Pi.single_apply,h.ne']
  change LinearMap.det (fderiv ℝ (changeHeight D) 0).toLinearMap = _
  rw [← LinearMap.det_toMatrix',he,Matrix.det_of_upperTriangular ht,← pivot_product hp,
    Real.sqrt_prod _ (fun i _ => (pivot_pos hp i).le)]
  apply prod_congr rfl
  intro i _
  have hn : i.val < i.succ.val := by simp
  simp [A,rotate,pad_single _ _ hn]

end Polygon.Transfer.NormalForm.Sectors.Chain
