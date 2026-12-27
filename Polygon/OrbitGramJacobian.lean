import Polygon.OrbitGramDerivative

/-! # Exact Jacobian from the transverse Gram matrix -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Gram
open Real Filter Topology
open scoped ContDiff
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℕ} {d : D}

variable {B : Field (D × Vec m) m} {A : D × Vec m → Vec m → Vec m}

def matrix (B : Field D m) (t : D) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of (fun i j => B t (Pi.single i 1) (Pi.single j 1))

def block (A : D × Vec m → Vec m → Vec m) (d : D) : Module.End ℝ (Vec m) :=
  (LinearMap.snd ℝ D (Vec m)).comp
    ((fderiv ℝ (normal A) (d,0)).toLinearMap.comp (LinearMap.inr ℝ D (Vec m)))

lemma Square.block_apply (S : Square B (d,0) A) (x : Vec m) : block A d x = A (d,0) x := by
  change (fderiv ℝ (normal A) (d,0) (0,x)).2 = _
  rw [S.normal_deriv]

lemma Square.polar (S : Square B (d,0) A) (H : Positive B (d,0)) (x y : Vec m) :
    B (d,0) x y = ∑ i, block A d x i * block A d y i := by
  have he (w) : B (d,0) w w = ∑ i, block A d w i ^ 2 := by
    rw [S.block_apply,S.form.self_of_nhds]
  have h := he (x+y)
  rw [H.add,H.symm _ x (x+y),H.symm _ y (x+y),H.add,H.add,H.symm _ y x,
    he x,he y,map_add] at h
  simp only [Pi.add_apply,add_sq,mul_assoc,Finset.sum_add_distrib,← Finset.mul_sum] at h
  linarith

theorem Square.det_sq [FiniteDimensional ℝ D] (S : Square B (d,0) A)
    (H : Positive B (d,0)) :
    (fderiv ℝ (normal A) (d,0)).det ^ 2 = (matrix B (d,0)).det := by
  let M := LinearMap.toMatrix' (block A d)
  have hM : matrix B (d,0) = M.transpose * M := by
    ext i j
    simp only [matrix,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply,M,
      LinearMap.toMatrix'_apply]
    exact S.polar H _ _
  have he : (fderiv ℝ (normal A) (d,0)).toLinearMap =
      LinearMap.prodMap LinearMap.id (block A d) := by
    apply LinearMap.ext
    intro v
    change fderiv ℝ (normal A) (d,0) v = (v.1,block A d v.2)
    rw [S.normal_deriv,S.block_apply]
  rw [ContinuousLinearMap.det,he,LinearMap.det_prodMap,LinearMap.det_id,one_mul,hM,
    Matrix.det_mul,Matrix.det_transpose,LinearMap.det_toMatrix',sq]

end Polygon.Transfer.NormalForm.Sectors.Gram

