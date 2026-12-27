import Polygon.CapacityGroundRepresentative
import Polygon.CapacityHelmFamily

/-! # Orientation of the normalized modes on the moving polygons -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open OrbitMark Filter Set MeasureTheory Strict Real
open scoped Topology NNReal RealInnerProductSpace
attribute [local instance] separable
variable {A R : Body} {P K : ℕ → Body} (T : Setting A R P K)

lemma Family.weakMode_eq (F : Family A R P K) (i j : ℕ) :
    (F.weakMode i j).1 = √(eigen (P i) j) • inclusion A ((F.q i).b j).val := by
  change inclusion A ((F.spaces.pair i).outerMode j) = _
  rw [Capacity.Pair.outerMode,F.spaces.mode,map_smul]
  rfl

theorem Setting.weak_mean (i : ℕ) :
    0 ≤ ∫ x in (T.family.outer i).pts, (T.family.weakMode i 0).1 x := by
  rw [Family.weakMode_eq]
  apply le_of_le_of_eq (mul_nonneg (Real.sqrt_nonneg (eigen (P i) 0)) (T.mean_nonneg i))
  rw [Basis.mean,← integral_const_mul]
  exact integral_congr_ae (ae_restrict_of_ae (Lp.coeFn_smul (√(eigen (P i) 0)) (inclusion A ((T.family.q i).b 0).val)).symm)

theorem Setting.scalar_positive {i : ℕ} {u : Plane → ℝ} (hs : ScalarMode T.family i 0 u)
    (hu : ContinuousOn u (T.family.outer i).pts) :
    ∀ p ∈ interior (T.family.outer i).pts, 0 < u p := by
  have hw := T.family.weakMode_weak i 0
  rw [OrbitFactor.eigen_congr (show Congruent (P i) (T.family.outer i) from
    ⟨optimal (K i) R,rfl⟩)] at hw
  obtain ⟨f,hc,he,hp⟩ := CornerRate.Kernel.positive_representative
    (T.family.weakMode_mem i 0) hw (T.family.weakMode_norm i 0) (T.weak_mean i)
  have h : EqOn u f (interior (T.family.outer i).pts) := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ isOpen_interior
      (hu.mono interior_subset) hc.continuousOn
    filter_upwards [ae_restrict_mem isOpen_interior.measurableSet,
      ae_restrict_of_ae hs,ae_restrict_of_ae he] with p h₁ h₂ h₃
    exact (h₂ h₁).symm.trans h₃
  intro p h'
  rw [h h']
  exact hp _ h'

end Polygon.Capacity.Dirichlet
