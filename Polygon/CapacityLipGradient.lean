import Polygon.CapacityAxial

/-! A Lipschitz scalar representative of a weak Dirichlet vector has
the classical gradient almost everywhere. Rademacher's theorem and
integration by parts identify each of the two scalar components. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Strict MeasureTheory Filter Set
open scoped Topology NNReal RealInnerProductSpace

variable {A : Body} {u : Plane → ℝ} {L : ℝ≥0}

lemma axial_integrable (v : Strict.Vector) (i : Fin 2) :
    LocallyIntegrable (fun p => ⟪v p,axis i⟫) volume := by
  have hh : MemLp (fun p => ⟪v p,axis i⟫) 2 volume := by
    refine (Lp.memLp v).of_le_mul ?_ (c := ‖axis i‖) ?_
    · exact ((Lp.stronglyMeasurable v).inner stronglyMeasurable_const).aestronglyMeasurable
    exact Eventually.of_forall fun p => (norm_inner_le_norm _ _).trans_eq (mul_comm _ _)
  exact hh.locallyIntegrable (by norm_num)

lemma axial_value {w : space A} {g : Plane → ℝ}
    (hw : ∀ᵐ p ∂volume, inclusion A w p = u p) (hg : Trials.Smooth g) (i : Fin 2) :
    ⟪inclusion A w,(pair (D_smooth hg i)).1⟫ = ∫ p, u p * D i g p := by
  have hv : ∀ᵐ p ∂volume, (pair (D_smooth hg i)).1 p = D i g p :=
    (scalar_mem (D_smooth hg i)).coeFn_toLp
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hw,hv] with p hp hq
  rw [hp,hq,Real.inner_apply,mul_comm]

lemma axial_ae {w : space A} (hu : LipschitzWith L u)
    (hw : ∀ᵐ p ∂volume, inclusion A w p = u p) (i : Fin 2) :
    ∀ᵐ p ∂volume, ⟪w.val p,axis i⟫ = lineDeriv ℝ u p (axis i) := by
  apply ae_eq_of_integral_contDiff_smul_eq (axial_integrable w.val i)
    (hu.locallyIntegrable_lineDeriv _)
  intro g h₁ h₂
  have hg : Trials.Smooth g := ⟨h₁,h₂⟩
  obtain ⟨V,hV⟩ := axial_test hg i
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport h₂ h₁ (by simp)
  have hi := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hu hM h₂ (axis i)
  simp only [smul_eq_mul]
  have hx : ⟪w.val,V⟫ = -⟪inclusion A w,(pair (D_smooth hg i)).1⟫ :=
    axial_weak (pair_mem w) hg hV
  rw [← axial_pair w.val hV,hx,axial_value hw hg,← integral_neg]
  simp_rw [mul_comm (g _)]
  rw [hi]
  apply integral_congr_ae
  filter_upwards with x
  rw [(h₁.differentiable (by simp) x).lineDeriv_eq_fderiv,map_neg,neg_mul,mul_comm,D]

theorem lip_gradient {w : space A} (hu : LipschitzWith L u)
    (hw : ∀ᵐ p ∂volume, inclusion A w p = u p) :
    ∀ᵐ p ∂volume, w.val p = grad u p := by
  filter_upwards [ae_all_iff.mpr (axial_ae hu hw),hu.ae_differentiableAt (μ := volume)]
    with p hp hdiff
  ext i
  rw [grad_component]
  have h := hp i
  rw [hdiff.lineDeriv_eq_fderiv] at h
  simpa [axis, EuclideanSpace.inner_single_right,D] using h

end Polygon.Capacity.Dirichlet
