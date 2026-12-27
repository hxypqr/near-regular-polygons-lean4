import Polygon.TailResolvent

/-! # Uniform estimates from the contour at level zero

The same two resolvent profiles work for every positive heat time.
Integration on a ray costs at most one inverse power of time. Recovering
the unnormalized trace introduces one more inverse power. -/

noncomputable section
namespace Polygon
namespace Tail.ArcHeat
open Real Filter Topology Set OrbitMark OrbitFactor

variable {t : ℝ}

def cost := ‖(2:ℂ)*Complex.I‖ * (‖lo‖ + ‖hi‖)
lemma cost_nonneg : 0 ≤ cost := by unfold cost; positivity

def normalized (ht : 0 < t) : Rays →L[ℝ] ℝ :=
  Complex.reCLM.comp ((transform ht 0).restrictScalars ℝ)

def ordinary (ht : 0 < t) : Rays →L[ℝ] ℝ := (4*π*t)⁻¹ • normalized ht

lemma normalized_eq (ht : 0 < t) (K : Body) :
    normalized ht (resolvent K 0) = U K t := by
  have h (j : ℕ) : eigen K j ≠ 0 :=
    ((first_positive _).trans_le (eigen_ordered _ (Nat.zero_le j))).ne'
  change (transform ht 0 (resolvent K 0)).re = _
  rw [spectral_identity ht h,above_zero,Complex.ofReal_re]

lemma ordinary_eq (ht : 0 < t) (K : Body) :
    ordinary ht (resolvent K 0) = heat K t := by
  change (4*π*t)⁻¹ * normalized ht (resolvent K 0) = _
  rw [normalized_eq,U,inv_mul_cancel_left₀ (by positivity)]

lemma normalized_bound (ht : 0 < t) (P : Rays) :
    ‖normalized ht P‖ ≤ cost * (t⁻¹)^1 * ‖P‖ := by
  have ha : ‖laplace ht lo_re P.1‖ ≤ t⁻¹ * ‖P‖ :=
    (ray_bound ht lo_re P.1).trans (mul_le_mul_of_nonneg_left
      (norm_fst_le P) (by positivity))
  have hb : ‖laplace ht hi_re P.2‖ ≤ t⁻¹ * ‖P‖ :=
    (ray_bound ht hi_re P.2).trans (mul_le_mul_of_nonneg_left
      (norm_snd_le P) (by positivity))
  change ‖(transform ht 0 P).re‖ ≤ _
  rw [Real.norm_eq_abs]
  refine (Complex.abs_re_le_norm _).trans ?_
  simp only [transform,neg_zero,zero_mul,exp_zero,Complex.ofReal_one,one_smul]
  change ‖(2:ℂ)*Complex.I * (lo * laplace ht lo_re P.1 - hi * laplace ht hi_re P.2)‖ ≤ _
  rw [norm_mul]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)).trans ?_
  rw [norm_mul lo,norm_mul hi]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left ha (norm_nonneg lo))
      (mul_le_mul_of_nonneg_left hb (norm_nonneg hi))) (norm_nonneg _)).trans ?_
  unfold cost
  exact le_of_eq (by ring)

lemma ordinary_bound (ht : 0 < t) (P : Rays) :
    ‖ordinary ht P‖ ≤ ((4*π)⁻¹ * cost) * (t⁻¹)^2 * ‖P‖ := by
  change ‖(4*π*t)⁻¹ * normalized ht P‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ (4*π*t)⁻¹)]
  refine (mul_le_mul_of_nonneg_left (normalized_bound ht P) (by positivity)).trans ?_
  rw [mul_inv]
  exact le_of_eq (by ring)

/-- The vector-valued function differentiated in the parameter is fixed.
Only the linear functional, not the vector, depends on the heat time. -/
theorem along {P : ℝ → Rays} (hp : ∀ j : ℕ, ContDiffOn ℝ j P (Icc 0 1))
    (L : ∀ t : ℝ, 0 < t → Rays →L[ℝ] ℝ) {C : ℝ} (hc : 0 ≤ C) (m : ℕ)
    (hl : ∀ t : ℝ, ∀ ht : 0 < t, ∀ v, ‖L t ht v‖ ≤ C*(t⁻¹)^m * ‖v‖)
    (j : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, ∀ ht : 0 < t,
      ContDiffOn ℝ j (L t ht ∘ P) (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin j (L t ht ∘ P) (Icc 0 1) s‖ ≤ B*(t⁻¹)^m := by
  have hu := uniqueDiffOn_Icc (show (0:ℝ) < 1 by norm_num)
  obtain ⟨A,hA⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hp j).continuousOn_iteratedDerivWithin (m:=j) le_rfl hu)
  have ha : 0 ≤ A := (norm_nonneg _).trans (hA 0 (left_mem_Icc.mpr zero_le_one))
  refine ⟨C*A,mul_nonneg hc ha,fun t ht =>
    ⟨(hp j).continuousLinearMap_comp _,fun s hs => ?_⟩⟩
  have he : iteratedDerivWithin j (L t ht ∘ P) (Icc 0 1) s =
      L t ht (iteratedDerivWithin j P (Icc 0 1) s) := by
    rw [iteratedDerivWithin,(L t ht).iteratedFDerivWithin_comp_left
      (hp j s hs) hu hs (i:=j) le_rfl]
    rfl
  rw [he]
  refine (hl t ht _).trans ((mul_le_mul_of_nonneg_left (hA s hs) (by positivity)).trans ?_)
  exact le_of_eq (by ring)

end Tail.ArcHeat
end Polygon
