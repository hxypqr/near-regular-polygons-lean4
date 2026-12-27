import Polygon.OrbitSquareRayQuasiDefect

/-! A two-mode reduction for weak eigenvalue problems on varying
forms. The gap estimate is used only to remove the complement of
the reference eigenspace. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology
open scoped RealInnerProductSpace
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {I : E →L[ℝ] F} {v : ℝ → Fin 2 → E} {μ : ℝ → Fin 2 → ℝ}
  {f w : Fin 2 → E} {K : Mat}
  {L Q : E →L[ℝ] E →L[ℝ] ℝ} {A M : ℝ → E → E → ℝ}
  {Λ C B P : ℝ}

lemma mass_gram_limit
    (hC : 0 ≤ C)
    (hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |M t u z - ⟪I u,I z⟫| ≤ C * |t| * ‖u‖ * ‖z‖)
    (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ‖v t i‖ ≤ B)
    (ho : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i j,
      M t (v t i) (v t j) = if i = j then (1:ℝ) else 0) :
    ∀ i j, Tendsto (fun t => ⟪I (v t i), I (v t j)⟫) (𝓝[≠] (0:ℝ))
      (𝓝 (if i = j then (1:ℝ) else 0)) := by
  intro i j
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hc : Tendsto (fun t : ℝ => C * |t| * B * B) (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((ht.abs.const_mul C).mul_const B).mul_const B
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) _ hc
  filter_upwards [hm,hb,ho] with t hmt hbt hot
  rw [Real.norm_eq_abs, abs_sub_comm, ← hot i j]
  have hB := (norm_nonneg _).trans (hbt i)
  exact (hmt _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left (hbt i) (by positivity))
    (hbt j) (norm_nonneg _) (by positivity))

/-- A pair of normalized eigenfunctions near a double eigenvalue.
The terms of degree at most two in the pulled-back forms determine
the fourth-order limit of the squared half-gap. -/
theorem quasi_form_limit
    (hC : 0 ≤ C)
    (ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |A t u z - (⟪u,z⟫ - Λ * ⟪I u,I z⟫ + t * L u z + t^2 * Q u z)| ≤
        C * |t|^3 * ‖u‖ * ‖z‖)
    (hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ u z,
      |M t u z - ⟪I u,I z⟫| ≤ C * |t| * ‖u‖ * ‖z‖)

    (hb : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, ‖v t i‖ ≤ B)
    (ho : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i j,
      M t (v t i) (v t j) = if i = j then (1:ℝ) else 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i u, A t u (v t i) = (μ t i - Λ) * M t u (v t i))
    (hμ : ∀ i, Tendsto (fun t => μ t i) (𝓝[≠] (0:ℝ)) (𝓝 Λ))
    (hproj : ∀ z : E, ‖z - ∑ i, ⟪I (f i), I z⟫ • f i‖ ≤
      P * ‖innerSL ℝ z - Λ • (innerSL ℝ (I z)).comp I‖)
    (hortho : ∀ i j, ⟪I (f i), I (f j)⟫ = if i = j then (1:ℝ) else 0)
    (hf : ∀ i u, ⟪f i,u⟫ = Λ * ⟪I (f i),I u⟫)
    (hw : ∀ i u, ⟪w i,u⟫ - Λ * ⟪I (w i),I u⟫ = -L (f i) u)
    (hK : K.IsSymm) (hk : ∀ i j, K i j = (Q (f i) + L (w i)) (f j)) :
    Tendsto (fun t => splitting (μ t 0) (μ t 1) / t^4) (𝓝[≠] (0:ℝ)) (𝓝 (value K)) := by
  have hv (j : Fin 2) :
      Tendsto (fun t => v t j - ∑ i, ⟪I (f i), I (v t j)⟫ • f i)
        (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    have hd := weak_defect_limit (v := fun t => v t j) (μ := fun t => μ t j)
      hC ha hm (hb.mono fun _ h => h j) (he.mono fun _ h => h j) (hμ j)
    apply squeeze_zero_norm (fun t => hproj (v t j))
    simpa using hd.norm.const_mul P
  have hpair (i j : Fin 2) :=
    weak_corrector_limit (v := fun t => v t j) (μ := fun t => μ t j - Λ)
      hC ha hm (hb.mono fun _ h => h j) (he.mono fun _ h => h j) (hf i) (hw i)
  exact quasi_weighted_limit (M := fun t i j => M t (f i + t • w i) (v t j))
    (c := fun _ => Λ) (Q := fun i => Q (f i) + L (w i))
    hortho hv (mass_gram_limit hC hm hb ho) hK hk
    (fun i j => (hpair i j).1) (fun i j => (hpair i j).2)

end Polygon.Square.MatrixSplit
