import Polygon.OrbitSquareRayMatrixColumns

/-! Reduction of weak quasimode equations to the two-dimensional
splitting formula. Mass orthogonality supplies the only norm bound
needed once the projection errors tend to zero in the energy space. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology
open scoped RealInnerProductSpace
variable {α : Type*} {l : Filter α} {M : α → Mat} {K : Mat}
  {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {I : E →L[ℝ] F} {f : Fin 2 → E} {v : α → Fin 2 → E}
  {Q : Fin 2 → (E →L[ℝ] ℝ)} {d : α → Fin 2 → ℝ}

lemma gram_perturbation {w z : α → Fin 2 → F}
    (hg : ∀ i j, Tendsto (fun t => ⟪w t i, w t j⟫) l
      (𝓝 (if i = j then (1:ℝ) else 0)))
    (he : ∀ i, Tendsto (fun t => w t i - z t i) l (𝓝 0)) :
    ∀ i j, Tendsto (fun t => ⟪z t i, z t j⟫) l
      (𝓝 (if i = j then (1:ℝ) else 0)) := by
  let e (t : α) (i : Fin 2) := w t i - z t i
  have hn (i) : Tendsto (fun t => ‖w t i‖) l (𝓝 (1:ℝ)) := by
    simp_rw [norm_eq_sqrt_real_inner]
    simpa using (hg i i).sqrt
  have hw (i j) : Tendsto (fun t => ⟪w t i, e t j⟫) l (𝓝 0) := by
    apply squeeze_zero_norm' (Eventually.of_forall fun t => norm_inner_le_norm _ _)
    simpa only [norm_zero, mul_zero] using (hn i).mul (he j).norm
  have hh (i j) : Tendsto (fun t => ⟪e t i, e t j⟫) l (𝓝 0) := by
    simpa only [inner_zero_right] using (he i).inner (𝕜 := ℝ) (he j)
  intro i j
  have ha := (((hg i j).sub (hw i j)).sub (hw j i)).add (hh i j)
  rw [sub_zero, sub_zero, add_zero] at ha
  apply ha.congr'
  filter_upwards with t
  rw [real_inner_comm (e t i) (w t j)]
  simp only [e, inner_sub_left, inner_sub_right]
  ring

lemma projection_coeff_error
    (hv : ∀ j, Tendsto (fun t => v t j - ∑ i, ⟪I (f i), I (v t j)⟫ • f i) l (𝓝 0))
    (hm : ∀ i j, Tendsto (fun t => M t i j - ⟪I (f i), I (v t j)⟫) l (𝓝 0)) :
    ∀ j, Tendsto (fun t => v t j - ∑ i, M t i j • f i) l (𝓝 0) := by
  intro j
  have he := tendsto_finsetSum Finset.univ fun i _ =>
    (hm i j).smul (tendsto_const_nhds (x := f i))
  simp only [zero_smul, Finset.sum_const_zero, sub_smul, Finset.sum_sub_distrib] at he
  simpa only [sub_zero, sub_sub_sub_cancel_right] using (hv j).sub he

lemma gram_coeff_limit
    (hf : ∀ i j, ⟪I (f i), I (f j)⟫ = if i = j then (1:ℝ) else 0)
    (hg : ∀ i j, Tendsto (fun t => ⟪I (v t i), I (v t j)⟫) l
      (𝓝 (if i = j then (1:ℝ) else 0)))
    (he : ∀ j, Tendsto (fun t => v t j - ∑ i, M t i j • f i) l (𝓝 0)) :
    ∀ i j, Tendsto (fun t => ∑ k, M t k i * M t k j) l
      (𝓝 (if i = j then (1:ℝ) else 0)) := by
  have hm (i) : Tendsto (fun t => I (v t i) - I (∑ k, M t k i • f k)) l (𝓝 0) := by
    simpa only [Function.comp_def, map_sub, map_zero] using
      (I.continuous.tendsto 0).comp (he i)
  intro i j
  apply (gram_perturbation (w := fun t i => I (v t i))
    (z := fun t i => I (∑ k, M t k i • f k)) hg hm i j).congr'
  filter_upwards with t
  simp only [map_sum, map_smul, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, hf]
  simp [mul_comm]

lemma weak_coeff_limit
    (hk : ∀ i j, K i j = Q i (f j))
    (he : ∀ j, Tendsto (fun t => v t j - ∑ i, M t i j • f i) l (𝓝 0))
    (hr : ∀ i j, Tendsto (fun t => M t i j * d t j - Q i (v t j)) l (𝓝 0)) :
    ∀ i j, Tendsto (fun t => (∑ k, K i k * M t k j) - M t i j * d t j) l (𝓝 0) := by
  intro i j
  have ha := (((Q i).continuous.tendsto 0).comp (he j)).add (hr i j)
  rw [map_zero, add_zero] at ha
  have hb := ha.neg
  rw [neg_zero] at hb
  apply hb.congr'
  filter_upwards with t
  simp only [Function.comp_apply, map_sub, map_sum, map_smul, smul_eq_mul, hk,
    mul_comm (M t _ j) (Q i _)]
  ring

/-- Quasimodes with first-order weak residuals. Neither the scale nor
a limiting orthogonal frame needs to be specified. -/
theorem quasi_limit
    (hf : ∀ i j, ⟪I (f i), I (f j)⟫ = if i = j then (1:ℝ) else 0)
    (hv : ∀ j, Tendsto (fun t => v t j - ∑ i, ⟪I (f i), I (v t j)⟫ • f i) l (𝓝 0))
    (hg : ∀ i j, Tendsto (fun t => ⟪I (v t i), I (v t j)⟫) l
      (𝓝 (if i = j then (1:ℝ) else 0)))
    (hK : K.IsSymm) (hk : ∀ i j, K i j = Q i (f j))
    (hm : ∀ i j, Tendsto (fun t => M t i j - ⟪I (f i), I (v t j)⟫) l (𝓝 0))
    (hr : ∀ i j, Tendsto (fun t => M t i j * d t j - Q i (v t j)) l (𝓝 0)) :
    Tendsto (fun t => ((d t 0 - d t 1)/2)^2) l (𝓝 (value K)) := by
  have he := projection_coeff_error hv hm
  exact column_limit (M := M) hK (gram_coeff_limit hf hg he) (weak_coeff_limit hk he hr)

end Polygon.Square.MatrixSplit
