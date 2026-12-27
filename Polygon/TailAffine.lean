import Polygon.TailActual

/-! # Pullback coefficients on the central triangular fan

Each triangle has two radial edges. Its Jacobian is the identity plus
the displacement matrix times the inverse reference frame. The mass
factor is the determinant and the stiffness matrix is det(A) A⁻¹ A⁻ᵀ.
The mixed block contains both off-diagonal pairings. -/
noncomputable section
namespace Polygon.Tail.Fan
open OrbitMark
variable {n : ℕ} [NeZero n]
abbrev Matrices (n : ℕ) := Fin n → Fin 2 → Fin 2 → ℂ

def radial (i : Fin n) : ℝ :=
  vertex n i 0 * vertex n (i+1) 1 - vertex n i 1 * vertex n (i+1) 0

def row (i : Fin n) (r : Fin 2) : space n →L[ℝ] ℝ :=
  (EuclideanSpace.proj r).comp (read i)

def component (i : Fin n) (r c : Fin 2) : space n →L[ℝ] ℝ :=
  if c = 0 then (radial i)⁻¹ • (vertex n (i+1) 1 • row i r - vertex n i 1 • row (i+1) r)
  else (radial i)⁻¹ • (vertex n i 0 • row (i+1) r - vertex n (i+1) 0 • row i r)

def chart (n : ℕ) [NeZero n] : space n →L[ℝ] Matrices n :=
  .pi fun i => .pi fun r => .pi fun c =>
    Complex.ofRealCLM.comp (component i r c)

omit [NeZero n] in
section
def entry (i : Fin n) (r c : Fin 2) : Matrices n →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => z i r c
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl }

def det (z : Matrices n) (i : Fin n) : ℂ :=
  (1 + entry i 0 0 z) * (1 + entry i 1 1 z) - entry i 0 1 z * entry i 1 0 z

@[simp] lemma det_zero (i : Fin n) : det 0 i = 1 := by simp [det]

lemma analytic_det (i : Fin n) : AnalyticAt ℂ (fun z => det z i) 0 := by
  unfold det
  exact ((analyticAt_const.add ((entry i 0 0).analyticAt _)).mul
    (analyticAt_const.add ((entry i 1 1).analyticAt _))).sub
      (((entry i 0 1).analyticAt _).mul ((entry i 1 0).analyticAt _))

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]

structure Block (F E : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] where
  xx : Operators F
  xy : Operators F
  yy : Operators F
  mass : Operators E

def stiffness (T : Block F E) (i : Fin n) (z : Matrices n) : Operators F :=
  let a := 1 + entry i 0 0 z
  let b := entry i 0 1 z
  let c := entry i 1 0 z
  let d := 1 + entry i 1 1 z
  ((d*d + b*b) / det z i - 1) • T.xx -
    ((d*c + b*a) / det z i) • T.xy +
    ((c*c + a*a) / det z i - 1) • T.yy

def forms (T : Fin n → Block F E) (z : Matrices n) : Coeff (Operators F) E :=
  (1 + ∑ i, stiffness (T i) i z, 1 + ∑ i, (det z i - 1) • (T i).mass)

@[simp] lemma forms_zero (T : Fin n → Block F E) : forms T 0 = (1,1) := by
  simp [forms, stiffness]

lemma analytic_stiffness (i : Fin n) (T : Block F E) :
    AnalyticAt ℂ (stiffness T i) 0 := by
  have ha := (analyticAt_const (v := (1:ℂ))).add ((entry i 0 0).analyticAt 0)
  have hb := (entry i 0 1).analyticAt 0
  have hc := (entry i 1 0).analyticAt 0
  have hd := (analyticAt_const (v := (1:ℂ))).add ((entry i 1 1).analyticAt 0)
  have hn : det 0 i ≠ 0 := by simp
  exact ((((((hd.mul hd).add (hb.mul hb)).div (analytic_det i) hn).sub
    analyticAt_const).smul analyticAt_const).sub
    ((((hd.mul hc).add (hb.mul ha)).div (analytic_det i) hn).smul analyticAt_const)).add
    (((((hc.mul hc).add (ha.mul ha)).div (analytic_det i) hn).sub
      analyticAt_const).smul analyticAt_const)

lemma analytic_forms (T : Fin n → Block F E) : AnalyticAt ℂ (forms T) 0 := by
  unfold forms
  apply AnalyticAt.prod <;> apply analyticAt_const.add <;> apply Finset.analyticAt_fun_sum
  · exact fun i _ => analytic_stiffness i (T i)
  · exact fun i _ => ((analytic_det i).sub analyticAt_const).smul analyticAt_const

end
end Polygon.Tail.Fan
