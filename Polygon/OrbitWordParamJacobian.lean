import Polygon.OrbitWordParamCoordinates

/-! # Jacobian of the anchored normal coordinates for every cycle length -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Matrix
open scoped ContDiff Matrix
open Hexagon.Packet.Quadratic (plus minus)

def left (x : V m) : Arms m :=
  Fin.cons 0 (fun i : Fin m => x (.inr (.inl i)))

def delta (x : V m) (i : Fin m) := x (.inr (.inl i)) - left x i.castSucc

def transform (c : Fin (m+1) → V m → ℝ) (x : V m) : V m
  | .inl i => x (.inl i) * c i x
  | .inr (.inl i) => plus (delta x i) (x (.inr (.inr i)))
  | .inr (.inr i) => minus (delta x i) (x (.inr (.inr i)))

lemma left_zero (i : Fin (m+1)) : left 0 i = 0 := by
  cases i using Fin.cases <;> simp [left]

lemma left_smooth (i : Fin (m+1)) : ContDiff ℝ ∞ (fun x : V m => left x i) := by
  cases i using Fin.cases <;> simp [left] <;> fun_prop

lemma transform_zero (c : Fin (m+1) → V m → ℝ) : transform c 0 = 0 := by
  ext i
  rcases i with i|(i|i) <;> simp [transform,delta,left_zero,plus,minus]

variable {c : Fin (m+1) → V m → ℝ}

lemma transform_smooth (hc : ∀ i, ContDiffAt ℝ ∞ (c i) 0) :
    ContDiffAt ℝ ∞ (transform c) 0 := by
  rw [contDiffAt_pi]
  intro i
  have hd (k : Fin m) : ContDiffAt ℝ ∞ (fun x : V m => delta x k) 0 :=
    (by fun_prop : ContDiffAt ℝ ∞ (fun x : V m => x (.inr (.inl k))) 0).sub (left_smooth k.castSucc).contDiffAt
  rcases i with i|(i|i)
  · exact (by fun_prop : ContDiffAt ℝ ∞ (fun x : V m => x (.inl i)) 0).mul (hc i)
  · exact ((hd i).add (by fun_prop : ContDiffAt ℝ ∞ (fun x : V m => x (.inr (.inr i))) 0)).div_const _
  · exact ((hd i).sub (by fun_prop : ContDiffAt ℝ ∞ (fun x : V m => x (.inr (.inr i))) 0)).div_const _

lemma transform_deriv (hc : ∀ i, ContDiffAt ℝ ∞ (c i) 0) (v : V m) :
    fderiv ℝ (transform c) 0 v = transform (fun i _ => c i 0) v := by
  have he : HasFDerivAt (transform c) (fderiv ℝ (transform c) 0) ((0:ℝ) • v) := by
    rw [zero_smul]
    exact ((transform_smooth hc).differentiableAt (by simp)).hasFDerivAt
  have hd := he.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const v)
  rw [one_smul] at hd
  apply hd.unique
  have hp (i : I m) : HasDerivAt (fun t : ℝ => (t • v) i) (v i) 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).mul_const (v i)
  have hm (i : I m) (j : Fin (m+1)) :
      HasDerivAt (fun t : ℝ => (t • v) i * c j (t • v)) (v i * c j 0) 0 := by
    have hu : DifferentiableAt ℝ (fun t : ℝ => c j (t • v)) 0 :=
      (show DifferentiableAt ℝ (c j) ((0:ℝ) • v) from by
        rw [zero_smul];exact (hc j).differentiableAt (by simp)).comp 0 (by fun_prop)
    simpa only [zero_smul,Pi.zero_apply,zero_mul,add_zero] using!
      (hp i).mul hu.hasDerivAt
  have hl (i : Fin (m+1)) : HasDerivAt (fun t : ℝ => left (t • v) i) (left v i) 0 := by
    cases i using Fin.cases
    · simpa [left] using hasDerivAt_const (0:ℝ) (0:ℝ)
    · rename_i i
      simpa only [left, Fin.cons_succ] using hp (.inr (.inl i))
  rw [hasDerivAt_pi]
  intro i
  rcases i with i|(i|i)
  · exact hm (.inl i) i
  · exact (((hp (.inr (.inl i))).sub (hl i.castSucc)).add (hp (.inr (.inr i)))).div_const _
  · exact (((hp (.inr (.inl i))).sub (hl i.castSucc)).sub (hp (.inr (.inr i)))).div_const _

def block (m : ℕ) (a : ℝ) : Matrix (Fin m ⊕ Fin m) (Fin m ⊕ Fin m) ℝ :=
  fromBlocks (a • (differenceMatrix m)ᵀ) (a • 1)
    (a • (differenceMatrix m)ᵀ) (-(a • 1))

lemma block_normal (m : ℕ) : |(block m (√2)⁻¹).det| = 1 := by
  let D := (differenceMatrix m)ᵀ
  let E : Matrix (Fin m) (Fin m) ℝ := 1
  let F := fromBlocks E (0 : Matrix (Fin m) (Fin m) ℝ) (-E) E
  have hf : F.det = 1 := by
    rw [show F = fromBlocks E 0 (-E) E by rfl,det_fromBlocks_zero₁₂]
    simp [E]
  let a := (√2)⁻¹
  have hb : F * block m a = fromBlocks (a • D) (a • E) 0 ((-2*a) • E) := by
    simp only [F,E,D,block,fromBlocks_multiply,neg_mul,one_mul,zero_mul,add_zero,
      neg_add_cancel]
    congr 2
    module
  change |(block m a).det| = 1
  rw [← one_mul (block m a).det,← hf,← det_mul,hb,det_fromBlocks_zero₂₁,
    det_smul,det_smul,det_transpose,difference_det,det_one,mul_one,mul_one,
    ← mul_pow,abs_pow]
  have ha : |a * (-2*a)| = 1 := by
    rw [show a * (-2*a) = -1 by
      dsimp [a]
      field_simp
      rw [Real.sq_sqrt (by norm_num)],abs_neg,abs_one]
  rw [ha,one_pow,hf]

lemma left_single (i : Fin (m+1)) (j : Fin m) :
    left (Pi.single (.inr (.inl j)) 1) i = if j.val+1=i.val then 1 else 0 := by
  cases i using Fin.cases with
  | zero => simp [left]
  | succ i => simp [left,Pi.single_apply,Fin.ext_iff,eq_comm]

lemma left_height (i j : Fin (m+1)) : left (Pi.single (.inl j) 1) i = 0 := by
  cases i using Fin.cases <;> simp [left]

lemma left_freq (i : Fin (m+1)) (j : Fin m) : left (Pi.single (.inr (.inr j)) 1) i = 0 := by
  cases i using Fin.cases <;> simp [left]

lemma delta_single (i j : Fin m) :
    delta (Pi.single (.inr (.inl j)) 1) i = (differenceMatrix m)ᵀ i j := by
  rw [delta,left_single]
  simp [differenceMatrix,Pi.single_apply,eq_comm]

set_option maxHeartbeats 700000 in
lemma transform_matrix (u : Fin (m+1) → ℝ) :
    (Matrix.of fun i j => transform (fun k _ => u k) (Pi.single j 1) i) =
      Matrix.fromBlocks (Matrix.diagonal u) 0 0 (block m (√2)⁻¹) := by
  ext i j
  rcases i with i|(i|i) <;> rcases j with j|(j|j)
  · by_cases h : i = j <;> simp [transform,Pi.single_apply,h]
  · simp [transform,Pi.single_apply]
  · simp [transform,Pi.single_apply]
  · simp [transform,delta,left_height,plus,Pi.single_apply]
  · simp only [of_apply,transform,delta_single]
    simp [plus,block,div_eq_mul_inv,mul_comm]
  · by_cases h : i = j <;>
      simp [transform,delta,left_freq,plus,block,Pi.single_apply,one_apply,h]
  · simp [transform,delta,left_height,minus,Pi.single_apply]
  · simp only [of_apply,transform,delta_single]
    simp [minus,block,div_eq_mul_inv,mul_comm]
  · by_cases h : i = j <;>
      simp [transform,delta,left_freq,minus,block,Pi.single_apply,one_apply,h,neg_div]

theorem transform_det (hc : ∀ i, ContDiffAt ℝ ∞ (c i) 0) :
    |(fderiv ℝ (transform c) 0).det| = |∏ i, c i 0| := by
  have he : LinearMap.toMatrix' (fderiv ℝ (transform c) 0).toLinearMap =
      Matrix.of fun i j => transform (fun k _ => c k 0) (Pi.single j 1) i := by
    ext i j
    rw [LinearMap.toMatrix'_apply]
    exact congrFun (transform_deriv hc (Pi.single j 1)) i
  change |LinearMap.det (fderiv ℝ (transform c) 0).toLinearMap| = _
  rw [← LinearMap.det_toMatrix',he,transform_matrix,
    Matrix.det_fromBlocks_zero₂₁,Matrix.det_diagonal,abs_mul,block_normal,mul_one]

end Polygon.Transfer.NormalForm
