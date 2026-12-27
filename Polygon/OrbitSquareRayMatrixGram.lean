import Polygon.OrbitSquareRayMatrix

/-! An almost orthogonal frame is eventually invertible. To remove
the inverse from a small residual E, use the identity
(E M⁻¹)(E M⁻¹)ᵀ = E (Mᵀ M)⁻¹ Eᵀ. Thus no limit of the frame or
bounds on either eigenvalue branch are needed. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology Matrix
variable {α : Type*} {l : Filter α} {M J : α → Mat} {u v : α → ℝ} {K : Mat}

theorem gram_unit (hg : Entries l (fun t => (M t)ᵀ * M t) 1) :
    ∀ᶠ t in l, IsUnit (M t) := by
  have hd : Tendsto (fun t => ((M t)ᵀ * M t).det) l (𝓝 ((1:Mat).det)) :=
    (continuous_id.matrix_det.tendsto (1:Mat)).comp (entries_iff.mp hg)
  rw [Matrix.det_one] at hd
  filter_upwards [hd.eventually_ne one_ne_zero] with t ht
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rw [Matrix.det_mul, Matrix.det_transpose] at ht
  exact left_ne_zero_of_mul ht

lemma rows_zero (hJ : Entries l (fun t => J t * (J t)ᵀ) 0) : Entries l J 0 := by
  intro i j
  have hd : Tendsto (fun t => Real.sqrt ((J t * (J t)ᵀ) i i)) l (𝓝 0) := by
    simpa using (hJ i i).sqrt
  rw [Matrix.zero_apply]
  apply squeeze_zero_norm' _ hd
  filter_upwards with t
  apply Real.le_sqrt_of_sq_le
  rw [Real.norm_eq_abs, sq_abs, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.transpose_apply, Matrix.transpose_apply]
  fin_cases j <;> norm_num <;> nlinarith [sq_nonneg (J t i 0), sq_nonneg (J t i 1)]

lemma product_gram (A B : Mat) :
    (A * B⁻¹) * (A * B⁻¹)ᵀ = A * (Bᵀ * B)⁻¹ * Aᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]

lemma residual_mul_inv (hg : Entries l (fun t => (M t)ᵀ * M t) 1)
    (hJ : Entries l J 0) :
    Entries l (fun t => J t * (M t)⁻¹) 0 := by
  have hInv : ContinuousAt Inv.inv (1 : Mat) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv', Matrix.det_one]
    exact continuousAt_inv₀ one_ne_zero
  have hi : Tendsto (fun t => ((M t)ᵀ * M t)⁻¹) l (𝓝 ((1:Mat)⁻¹)) :=
    hInv.tendsto.comp (entries_iff.mp hg)
  have ht : Tendsto (fun t => (J t)ᵀ) l (𝓝 ((0:Mat)ᵀ)) :=
    (continuous_id.matrix_transpose.tendsto (0:Mat)).comp (entries_iff.mp hJ)
  apply rows_zero
  simp_rw [product_gram]
  apply entries_iff.mpr
  simpa only [zero_mul] using ((entries_iff.mp hJ).mul hi).mul ht

theorem conjugate_of_residual {D : α → Mat}
    (hg : Entries l (fun t => (M t)ᵀ * M t) 1)
    (hr : Entries l (fun t => K * M t - M t * D t) 0) :
    Entries l (fun t => M t * D t * (M t)⁻¹) K := by
  have hh := (entries_iff.mp (residual_mul_inv hg hr))
  have h := (tendsto_const_nhds (x := K)).sub hh
  rw [sub_zero] at h
  apply entries_iff.mpr
  apply h.congr'
  filter_upwards [gram_unit hg] with t ht
  rw [sub_mul, Matrix.mul_nonsing_inv_cancel_right _ _
    ((Matrix.isUnit_iff_isUnit_det _).mp ht), sub_sub_cancel]

theorem residual_limit (hK : K.IsSymm)
    (hg : Entries l (fun t => (M t)ᵀ * M t) 1)
    (hr : Entries l (fun t => K * M t - M t * diagPair (u t) (v t)) 0) :
    Tendsto (fun t => ((u t - v t)/2)^2) l (𝓝 (value K)) :=
  similarity_limit hK (gram_unit hg) (conjugate_of_residual hg hr)

end Polygon.Square.MatrixSplit
