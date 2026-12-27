import Polygon.OrbitWordParamModesReal

/-! # Weak Laplacian of a Dirichlet mode localized through an arbitrary wall -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

variable {χ : Plane → ℝ} {K : Body}

/-- A compactly supported scalar cutoff, its gradient and Laplacian act
on whole-plane zero extensions. No separation from the wall is required. -/
structure Cut (χ : Plane → ℝ) where
  smooth : Trials.Smooth χ
  mul : Multiplier χ
  lap : Multiplier (Strict.lap χ)

theorem exists_cut (h : Trials.Smooth χ) : Nonempty (Cut χ) :=
  ⟨h,Classical.choice (multiplier h),Classical.choice (multiplier (Strict.lap_smooth h))⟩

namespace Cut

variable (W : Cut χ)

lemma sym_scalar (u v : Strict.Scalar) : ⟪W.mul.scalar u,v⟫_ℝ = ⟪u,W.mul.scalar v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.mul.scalar_eq u,W.mul.scalar_eq v] with x hu hv
  rw [hu,hv,Real.inner_apply,Real.inner_apply]
  ring

lemma sym_vector (u v : Strict.Vector) : ⟪W.mul.vector u,v⟫_ℝ = ⟪u,W.mul.vector v⟫_ℝ := by
  rw [L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.mul.vector_eq u,W.mul.vector_eq v] with x hu hv
  rw [hu,hv,real_inner_smul_left,real_inner_smul_right]

def flux (u : Strict.Vector) : Strict.Scalar := ContinuousLinearMap.adjoint W.mul.deriv u

lemma flux_ae (u : Strict.Vector) :
    ∀ᵐ x ∂volume, W.flux u x = ⟪Strict.grad χ x,u x⟫_ℝ := by
  have hc : Continuous (Strict.grad χ) :=
    (InnerProductSpace.toDual ℝ Plane).symm.continuous.comp
      (W.smooth.cd.continuous_fderiv (by simp))
  have hs : HasCompactSupport (Strict.grad χ) :=
    (W.smooth.cp.fderiv ℝ).comp_left (g := (InnerProductSpace.toDual ℝ Plane).symm) (by simp)
  obtain ⟨L,_,hb⟩ := bounded_compact hc hs
  let g := fun x => ⟪Strict.grad χ x,u x⟫_ℝ
  have hm : MemLp g 2 volume := by
    refine (Lp.memLp u).of_le_mul (c:=L)
      (hc.aestronglyMeasurable.inner (Lp.aestronglyMeasurable u)) ?_
    filter_upwards with x
    exact (norm_inner_le_norm (Strict.grad χ x) (u x)).trans (mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _))
  suffices W.flux u = hm.toLp g by
    rw [this]
    exact hm.coeFn_toLp
  apply ext_inner_left ℝ
  intro v
  rw [flux,ContinuousLinearMap.adjoint_inner_right,L2.inner_def,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [W.mul.deriv_eq v,hm.coeFn_toLp] with x hv hg
  rw [hv,hg,real_inner_smul_left,Real.inner_apply,mul_comm]

/-- Commutator of the positive Dirichlet Laplacian and multiplication by χ. -/
def source (z : Strict.Pair) : Strict.Scalar :=
  (-2:ℝ) • W.flux z.2 - W.lap.scalar z.1

theorem source_ae (z : Strict.Pair) :
    ∀ᵐ x ∂volume, W.source z x =
      -2 * ⟪Strict.grad χ x,z.2 x⟫_ℝ - Strict.lap χ x * z.1 x := by
  unfold source
  filter_upwards [Lp.coeFn_sub ((-2:ℝ) • W.flux z.2) (W.lap.scalar z.1),
    Lp.coeFn_smul (-2:ℝ) (W.flux z.2),W.flux_ae z.2,W.lap.scalar_eq z.1] with x h hs he hl
  rw [h,Pi.sub_apply,hs,Pi.smul_apply,he,hl,smul_eq_mul]

theorem localized {Λ : ℝ} {z : Strict.Pair} (hz : z ∈ Strict.H0 K) (hw : Strict.Weak K z Λ)
    {v : Strict.Pair} (hv : v ∈ Strict.H0 K) :
    ⟪v.2,(W.mul.act z).2⟫_ℝ =
      Λ * ⟪v.1,W.mul.scalar z.1⟫_ℝ + ⟪v.1,W.source z⟫_ℝ := by
  have h := hw _ (W.mul.preserves W.smooth hv)
  rw [W.mul.act_eq] at h ⊢
  simp only [inner_add_right] at h ⊢
  rw [real_inner_comm (W.mul.scalar v.1),W.sym_scalar,
      real_inner_comm (W.mul.vector v.2),W.sym_vector,real_inner_comm (W.mul.deriv v.1)] at h
  rw [source,inner_sub_right,real_inner_smul_right,flux,ContinuousLinearMap.adjoint_inner_right,
    green_pairs W.mul W.lap W.smooth hv hz]
  linarith only [h]

theorem calibrated_local (K : Body) (j : ℕ) :
    W.mul.act (modePair K j) ∈ Strict.H0 K ∧
    ∀ v ∈ Strict.H0 K,
      ⟪v.2,(W.mul.act (modePair K j)).2⟫_ℝ =
        speed K j ^ 2 * ⟪v.1,W.mul.scalar (modePair K j).1⟫_ℝ +
          ⟪v.1,W.source (modePair K j)⟫_ℝ := by
  rw [(calibrated K j).1]
  exact ⟨W.mul.preserves W.smooth (modePair_H0 K j),fun _ hv =>
    W.localized (modePair_H0 K j) (modePair_all K j) hv⟩

end Cut

end DirichletMode

end Polygon.Transfer.NormalForm
