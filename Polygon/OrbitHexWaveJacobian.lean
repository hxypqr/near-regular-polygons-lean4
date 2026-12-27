import Polygon.OrbitHexWaveCoordinates

/-! The mixed longitudinal/frequency block has determinant one.
The nonlinear factors enter as a diagonal matrix at the origin. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Quadratic
open Real Transfer Matrix
open scoped ContDiff Matrix

def transform (c : Fin 3 → V → ℝ) (x : V) : V :=
  ![x 0 * c 0 x,x 1 * c 1 x,x 2 * c 2 x,
    plus (x 3) (x 5),plus (x 4-x 3) (x 6),
    minus (x 3) (x 5),minus (x 4-x 3) (x 6)]

lemma transform_zero (c : Fin 3 → V → ℝ) : transform c 0 = 0 := by
  ext i
  fin_cases i <;> simp [transform,plus,minus]

variable {c : Fin 3 → V → ℝ}

lemma transform_smooth (hc : ∀ i, ContDiffAt ℝ ∞ (c i) 0) :
    ContDiffAt ℝ ∞ (transform c) 0 := by
  rw [contDiffAt_pi]
  intro i
  fin_cases i <;> simp [transform,plus,minus] <;> fun_prop

lemma transform_deriv (hc : ∀ i, ContDiffAt ℝ ∞ (c i) 0) (v : V) :
    fderiv ℝ (transform c) 0 v = transform (fun i _ => c i 0) v := by
  have he : HasFDerivAt (transform c) (fderiv ℝ (transform c) 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact ((transform_smooth hc).differentiableAt (by simp)).hasFDerivAt
  have hd := he.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const v)
  rw [one_smul] at hd
  apply hd.unique
  have hp (i : Fin 7) : HasDerivAt (fun t : ℝ => (t • v) i) (v i) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
  have hm (i : Fin 7) (j : Fin 3) :
      HasDerivAt (fun t : ℝ => (t • v) i * c j (t • v)) (v i * c j 0) 0 := by
    have hu : DifferentiableAt ℝ (fun t : ℝ => c j (t • v)) 0 :=
      (show DifferentiableAt ℝ (c j) ((0:ℝ) • v) from by
        rw [zero_smul];exact (hc j).differentiableAt (by simp)).comp 0 (by fun_prop)
    simpa only [zero_smul,Pi.zero_apply,zero_mul,add_zero] using!
      (hp i).mul hu.hasDerivAt
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hm 0 0
  · exact hm 1 1
  · exact hm 2 2
  · exact ((hp 3).add (hp 5)).div_const _
  · exact (((hp 4).sub (hp 3)).add (hp 6)).div_const _
  · exact ((hp 3).sub (hp 5)).div_const _
  · exact (((hp 4).sub (hp 3)).sub (hp 6)).div_const _

def block (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, 0, a, 0; -a, a, 0, a; a, 0, -a, 0; -a, a, 0, -a]

set_option maxHeartbeats 1200000 in
lemma block_det (a : ℝ) : (block a).det = 4*a^4 := by
  rw [det_succ_row_zero]
  rw [Fin.sum_univ_four]
  have hx : block a 0 1 = 0 := rfl
  have hy : block a 0 3 = 0 := rfl
  rw [hx,hy,mul_zero,zero_mul,mul_zero,zero_mul,add_zero,add_zero]
  have hm₀ : (block a).submatrix Fin.succ (0:Fin 4).succAbove =
      !![a, 0, a; 0, -a, 0; a, 0, -a] := by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  have hm₂ : (block a).submatrix Fin.succ (2:Fin 4).succAbove =
      !![-a, a, a; a, 0, 0; -a, a, -a] := by
    ext i j;fin_cases i <;> fin_cases j <;> rfl
  rw [hm₀,hm₂,det_fin_three,det_fin_three]
  change (-1:ℝ)^0 * a * (a * (-a) * (-a) - a * 0 * 0 - 0 * 0 * (-a) + 0 * 0 * a +
    a * 0 * 0 - a * (-a) * a) + (-1:ℝ)^2 * a * ((-a) * 0 * (-a) - (-a) * 0 * a -
      a * a * (-a) + a * 0 * (-a) + a * a * a - a * 0 * (-a)) = 4*a^4
  ring

lemma block_normal : (block ((√2)⁻¹)).det = 1 := by
  rw [block_det,inv_pow,show (4:ℕ) = 2*2 from rfl,pow_mul,sq_sqrt (by norm_num)]
  norm_num


set_option maxHeartbeats 1600000 in
lemma transform_matrix (u : Fin 3 → ℝ) :
    Matrix.reindex (finSumFinEquiv (m:=3) (n:=4)).symm (finSumFinEquiv (m:=3) (n:=4)).symm
      (Matrix.of fun i j => transform (fun k _ => u k) (Pi.single j 1) i) =
      Matrix.fromBlocks (Matrix.diagonal u) 0 0 (block (√2)⁻¹) := by
  have h0 (i : Fin 3) : finSumFinEquiv (m:=3) (n:=4) (Sum.inl i) =
      (![0,1,2] : Fin 3 → Fin 7) i := by fin_cases i <;> rfl
  have h1 (i : Fin 4) : finSumFinEquiv (m:=3) (n:=4) (Sum.inr i) =
      (![3,4,5,6] : Fin 4 → Fin 7) i := by fin_cases i <;> rfl
  ext i j
  rw [Matrix.reindex_apply,Matrix.submatrix_apply,Equiv.symm_symm]
  rcases i with i|i <;> rcases j with j|j <;>
    simp only [h0,h1] <;>
    fin_cases i <;> fin_cases j <;>
    simp +decide [transform,block,plus,minus,Matrix.cons_val,
      Matrix.fromBlocks,Pi.single_apply,div_eq_mul_inv]

theorem transform_det (hc : ∀ i, ContDiffAt ℝ ∞ (c i) 0) :
    (fderiv ℝ (transform c) 0).det = ∏ i, c i 0 := by
  have he : LinearMap.toMatrix' (fderiv ℝ (transform c) 0).toLinearMap =
      Matrix.of fun i j => transform (fun k _ => c k 0) (Pi.single j 1) i := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (transform_deriv hc (Pi.single j 1)) i
  change LinearMap.det (fderiv ℝ (transform c) 0).toLinearMap = _
  rw [← LinearMap.det_toMatrix',he,
    ← Matrix.det_reindex_self (finSumFinEquiv (m:=3) (n:=4)).symm,transform_matrix,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal,block_normal,mul_one]

end Polygon.Hexagon.Packet.Quadratic
