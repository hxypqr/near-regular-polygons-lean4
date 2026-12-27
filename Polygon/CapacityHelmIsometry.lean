import Polygon.StrictGreen

/-! Covariance of the planar Laplacian under any Euclidean isometry. -/

noncomputable section
namespace Polygon.Strict.Helm
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

variable {u v : Plane → ℝ}

lemma smooth_iso (e : Plane ≃ᵢ Plane) (hu : Trials.Smooth u) : Trials.Smooth (u ∘ e) :=
  ⟨hu.cd.comp e.toRealAffineIsometryEquiv.toContinuousAffineEquiv.toContinuousAffineMap.contDiff,
    hu.cp.comp_homeomorph e.toHomeomorph⟩

lemma smooth_sub (hu : Trials.Smooth u) (hv : Trials.Smooth v) : Trials.Smooth (u-v) :=
  ⟨hu.cd.sub hv.cd,hu.cp.sub hv.cp⟩

lemma twice (hu : Trials.Smooth u) (x v : Plane) :
    fderiv ℝ (fun z => fderiv ℝ u z v) x v = iteratedFDeriv ℝ 2 u x ![v,v] := by
  have hd := (hu.cd.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).differentiable (by simp) x
  rw [fderiv_clm_apply hd (differentiableAt_const v),fderiv_const_apply,iteratedFDeriv_two_apply]
  simp

lemma lap_eq (hu : Trials.Smooth u) : lap u = Laplacian.laplacian u := by
  funext x
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    (EuclideanSpace.basisFun (Fin 2) ℝ),lap,Pi.add_apply]
  simp only [Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply]
  exact congrArg₂ (· + ·) (twice hu x (axis 0)) (twice hu x (axis 1))

lemma lap_sub (hu : Trials.Smooth u) (hv : Trials.Smooth v) (x : Plane) :
    lap (u-v) x = lap u x - lap v x := by
  rw [lap_eq (smooth_sub hu hv),lap_eq hu,lap_eq hv]
  exact (hu.cd.of_le (show 2 ≤ (∞ : WithTop ℕ∞) by decide)).contDiffAt.laplacian_sub
    (hv.cd.of_le (show 2 ≤ (∞ : WithTop ℕ∞) by decide)).contDiffAt

lemma iso_fderiv (e : Plane ≃ᵢ Plane) (hu : Differentiable ℝ u) (x v : Plane) :
    fderiv ℝ (u ∘ e) x v = fderiv ℝ u (e x) (e.toRealLinearIsometryEquiv v) := by
  have hh : HasFDerivAt e e.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap x := by
    have h := (e.toRealLinearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
      (x:=x)).add_const (e 0)
    simpa [IsometryEquiv.toRealLinearIsometryEquiv_apply] using h
  rw [((hu _).hasFDerivAt.comp x hh).fderiv]
  rfl

lemma lap_iso (e : Plane ≃ᵢ Plane) (hu : Trials.Smooth u) : lap (u ∘ e) = lap u ∘ e := by
  have ht (v : Plane) : Differentiable ℝ (fun z => fderiv ℝ u z v) :=
    ((hu.cd.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
      contDiff_const).differentiable (by simp)
  funext x
  rw [Function.comp_apply,lap_eq hu,InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u
    ((EuclideanSpace.basisFun (Fin 2) ℝ).map e.toRealLinearIsometryEquiv),
    lap,Pi.add_apply]
  simp only [Fin.sum_univ_two]
  have hd (i : Fin 2) : D i (u ∘ e) =
      (fun z => fderiv ℝ u z (e.toRealLinearIsometryEquiv (axis i))) ∘ e :=
    funext fun z => iso_fderiv e (hu.cd.differentiable (by simp)) z (axis i)
  rw [hd,hd,D,D,iso_fderiv e (ht _),iso_fderiv e (ht _),twice hu,twice hu]
  simp only [OrthonormalBasis.map_apply,EuclideanSpace.basisFun_apply,axis]

end Polygon.Strict.Helm
