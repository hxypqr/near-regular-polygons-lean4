import Polygon.OrbitSquareRayQuasiWeak

/-! Control of the energy defect by the weak eigenvalue equation, the
two form estimates and the convergence of the eigenvalue. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {I : E →L[ℝ] F} {v : ℝ → E} {μ : ℝ → ℝ}
  {L Q : E →L[ℝ] E →L[ℝ] ℝ} {A M : ℝ → E → E → ℝ}
  {Λ C B : ℝ}

private lemma mass_abs_bound {t : ℝ} {u z : E}
    (hm : |M t u z - ⟪I u,I z⟫| ≤ C * |t| * ‖u‖ * ‖z‖) :
    |M t u z| ≤ (‖I‖^2 + C * |t|) * ‖u‖ * ‖z‖ := by
  have hh : |⟪I u,I z⟫| ≤ ‖I‖^2 * ‖u‖ * ‖z‖ := by
    rw [← Real.norm_eq_abs]
    refine (norm_inner_le_norm _ _).trans ?_
    calc
      _ ≤ (‖I‖ * ‖u‖) * (‖I‖ * ‖z‖) :=
        mul_le_mul (I.le_opNorm u) (I.le_opNorm z) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  rw [add_mul, add_mul]
  exact sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans hm) |>.trans
    (add_le_add_left hh _)

lemma weak_defect_bound {t d : ℝ} {z : E}
    (hC : 0 ≤ C)
    (ha : ∀ u, |A t u z - (⟪u,z⟫ - Λ * ⟪I u,I z⟫ + t * L u z + t^2 * Q u z)| ≤
      C * |t|^3 * ‖u‖ * ‖z‖)
    (hm : ∀ u, |M t u z - ⟪I u,I z⟫| ≤ C * |t| * ‖u‖ * ‖z‖)
    (he : ∀ u, A t u z = d * M t u z) :
    ‖innerSL ℝ z - Λ • (innerSL ℝ (I z)).comp I‖ ≤
      (|d| * (‖I‖^2 + C * |t|) + C * |t|^3 + |t| * ‖L‖ + |t|^2 * ‖Q‖) * ‖z‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  change ‖⟪z,u⟫ - Λ * ⟪I z,I u⟫‖ ≤ _
  rw [Real.norm_eq_abs, real_inner_comm u, real_inner_comm (I u)]
  let R := A t u z - (⟪u,z⟫ - Λ * ⟪I u,I z⟫ + t * L u z + t^2 * Q u z)
  have hr : ⟪u,z⟫ - Λ * ⟪I u,I z⟫ = d * M t u z - R - t * L u z - t^2 * Q u z := by
    unfold R
    rw [he]
    ring
  have hl (s : ℝ) (T : E →L[ℝ] E →L[ℝ] ℝ) :
      |s * T u z| ≤ |s| * (‖T‖ * ‖u‖ * ‖z‖) := by
    rw [abs_mul, ← Real.norm_eq_abs (T u z)]
    exact mul_le_mul_of_nonneg_left (T.le_opNorm₂ u z) (abs_nonneg _)
  have hd : |d * M t u z| ≤ |d| * ((‖I‖^2 + C * |t|) * ‖u‖ * ‖z‖) := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (mass_abs_bound (hm u)) (abs_nonneg _)
  rw [hr]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add hd (ha u))) (hl t L))) (hl (t^2) Q)).trans ?_)
  rw [abs_pow]
  exact le_of_eq (by ring)

theorem weak_defect_limit
    (hC : 0 ≤ C)
    (ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |A t u z - (⟪u,z⟫ - Λ * ⟪I u,I z⟫ + t * L u z + t^2 * Q u z)| ≤
        C * |t|^3 * ‖u‖ * ‖z‖)
    (hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |M t u z - ⟪I u,I z⟫| ≤ C * |t| * ‖u‖ * ‖z‖)

    (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ‖v t‖ ≤ B)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u, A t u (v t) = (μ t - Λ) * M t u (v t))
    (hμ : Tendsto μ (𝓝[≠] (0:ℝ)) (𝓝 Λ)) :
    Tendsto (fun t => innerSL ℝ (v t) - Λ • (innerSL ℝ (I (v t))).comp I)
      (𝓝[≠] (0:ℝ)) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun t => (|μ t - Λ| * (‖I‖^2 + C * |t|) + C * |t|^3 +
      |t| * ‖L‖ + |t|^2 * ‖Q‖) * B) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa using (((((hμ.sub_const Λ).abs.mul
      ((ht.abs.const_mul C).const_add (‖I‖^2))).add
      ((ht.abs.pow 3).const_mul C)).add (ht.abs.mul_const ‖L‖)).add
        ((ht.abs.pow 2).mul_const ‖Q‖)).mul_const B
  apply squeeze_zero_norm' _ hc
  filter_upwards [ha,hm,hb,he] with t hat hmt hbt het
  exact (weak_defect_bound hC (fun u => hat u _) (fun u => hmt u _) het).trans
    (mul_le_mul_of_nonneg_left hbt (by positivity))

end Polygon.Square.MatrixSplit
