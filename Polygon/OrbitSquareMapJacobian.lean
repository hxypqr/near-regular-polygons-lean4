import Polygon.OrbitSquareMapExtension

/-! # Jacobian of the actual square map -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open OrbitMark Filter Topology Set Selection

def diffSquare (x : Slice) (p : Plane) : Plane →L[ℝ] Plane :=
  axis₁.toContinuousLinearMap.smulRight
      (colA x + (2 * axis₂ p) • (gramU x • colA x + gramV x • colB x)) +
  axis₂.toContinuousLinearMap.smulRight
      (colB x + (2 * axis₁ p) • (gramU x • colA x + gramV x • colB x))

lemma diffSquare_apply (x : Slice) (p q : Plane) :
    diffSquare x p q = axis₁ q •
      (colA x + (2 * axis₂ p) • (gramU x • colA x + gramV x • colB x)) +
    axis₂ q • (colB x + (2 * axis₁ p) • (gramU x • colA x + gramV x • colB x)) := rfl

lemma mapSquare_deriv (x : Slice) (p : Plane) : HasFDerivAt (mapSquare x) (diffSquare x p) p := by
  have h₁ : HasFDerivAt axis₁ axis₁.toContinuousLinearMap p :=
    axis₁.toContinuousLinearMap.hasFDerivAt
  have h₂ : HasFDerivAt axis₂ axis₂.toContinuousLinearMap p :=
    axis₂.toContinuousLinearMap.hasFDerivAt
  have hh := ((h₁.smul_const (colA x)).fun_add (h₂.smul_const (colB x))).fun_add
    (((h₁.const_mul 2).fun_mul h₂).smul_const (gramU x • colA x + gramV x • colB x))
  convert! hh using 1
  apply ContinuousLinearMap.ext
  intro q
  simp only [diffSquare_apply,_root_.add_apply,ContinuousLinearMap.smulRight_apply,
    _root_.smul_apply,show axis₁.toContinuousLinearMap q = axis₁ q from rfl,
    show axis₂.toContinuousLinearMap q = axis₂ q from rfl,smul_eq_mul]
  module

private lemma linear_wedge (L : Plane →ₗ[ℝ] Plane) (p q : Plane) :
    wedge (L p) (L q) = L.det * wedge p q := by
  let e := EuclideanSpace.basisFun (Fin 2) ℝ
  have hs (p : Plane) : p = p 0 • e 0 + p 1 • e 1 := by
    simpa [e,Fin.sum_univ_two] using (e.sum_repr p).symm
  have hd : L.det = wedge (L (e 0)) (L (e 1)) := by
    rw [← LinearMap.det_toMatrix e.toBasis,Matrix.det_fin_two]
    simp [wedge,e,LinearMap.toMatrix_apply,OrthonormalBasis.coe_toBasis]
    ring
  rw [hd]
  conv => lhs; rw [hs p,hs q,map_add,map_add,map_smul,map_smul,map_smul,map_smul]
  simp [wedge]
  ring

def density (x : Slice) (p : Plane) :=
  det x * (1 + 2 * gramU x * axis₂ p + 2 * gramV x * axis₁ p)

lemma jacobian (x : Slice) (p : Plane) : (diffSquare x p).det = density x p := by
  have he := linear_wedge (diffSquare x p).toLinearMap (frame 1 0) (frame 0 1)
  simp only [frame_wedge,mul_one,mul_zero,sub_zero,ContinuousLinearMap.coe_coe,
    diffSquare_apply,axis₁_frame,axis₂_frame,one_smul,zero_smul,zero_add,add_zero] at he
  change (diffSquare x p).toLinearMap.det = _
  rw [← he,density,← determinant]
  simp [wedge]
  ring

private lemma continuous_component {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (T : V →ₗ[ℝ] Params) (i : Fin 5) :
    Continuous (fun x => T x i) :=
  ((LinearMap.proj i).comp T).continuous_of_finiteDimensional

lemma small_gram : ∀ᶠ x in 𝓝 (0:Slice), |gramU x| < 1/8 ∧ |gramV x| < 1/8 := by
  have h (i : Fin 5) : Continuous (coord i) :=
    continuous_component (V:=↥(space 4)) chart.symm.toLinearMap i
  have hd : det 0 ≠ 0 := det_zero.trans_ne one_ne_zero
  have hdet : ContinuousAt det 0 := by unfold det l a b z; fun_prop
  have hu : ContinuousAt gramU 0 := by
    unfold gramU
    apply ContinuousAt.div _ hdet hd
    simp only [l,a,b,z,u,v]
    fun_prop
  have hv : ContinuousAt gramV 0 := by
    unfold gramV
    apply ContinuousAt.div _ hdet hd
    simp only [l,a,b,z,u,v]
    fun_prop
  exact (hu.abs.eventually (gt_mem_nhds (by norm_num [gramU,u,v,coord] :
    |gramU 0| < 1/8))).and (hv.abs.eventually (gt_mem_nhds
      (by norm_num [gramV,u,v,coord] : |gramV 0| < 1/8)))

lemma density_positive : ∀ᶠ x in 𝓝 (0:Slice), ∀ p ∈ wide, 0 < density x p := by
  filter_upwards [small_gram,positive] with x hx hd p hp
  refine mul_pos hd ?_
  have h (s t : ℝ) (hs : |s| < 1/8) (ht : |t| < 1) : -(1/8:ℝ) < s*t :=
    (abs_lt.mp (show |s*t| < 1/8 by
      rw [abs_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (abs_nonneg _) ht.le) hs)).1
  linarith [h _ _ hx.1 hp.2,h _ _ hx.2 hp.1]

end OrbitFactor.Quad.Physical
end Polygon
