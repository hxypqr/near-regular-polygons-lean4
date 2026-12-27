import Polygon.OrbitSpatialExactShift

/-! # Unit Jacobian coordinates for longitudinal time and frequency -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory
variable {k : ℕ}

abbrev Vector (k : ℕ) := Fin (k+1) → ℝ

def anchor (p : Fin k → Fin (k+1)) : Vector k →ₗ[ℝ] Vector k where
  toFun u := Fin.cases (u 0) (fun i => u i.succ - u (p i))
  map_add' u v := by
    ext i
    cases i using Fin.cases <;> simp
    ring
  map_smul' c u := by
    ext i
    cases i using Fin.cases <;> simp [mul_sub]

variable {p : Fin k → Fin (k+1)}

@[simp] lemma anchor_zero (p : Fin k → Fin (k+1)) (u : Vector k) :
    anchor p u 0 = u 0 := by simp [anchor]

@[simp] lemma anchor_succ (p : Fin k → Fin (k+1)) (u : Vector k) (i : Fin k) :
    anchor p u i.succ = u i.succ - u (p i) := by simp [anchor]

theorem anchor_det (hp : ∀ i, p i < i.succ) : LinearMap.det (anchor p) = 1 := by
  let A := LinearMap.toMatrix' (anchor p)
  have ht : A.BlockTriangular OrderDual.toDual := by
    intro i j hij
    change i < j at hij
    dsimp only [A]
    rw [LinearMap.toMatrix'_apply]
    cases i using Fin.cases with
    | zero => simp [hij.ne]
    | succ i => simp [hij.ne,(lt_trans (hp i) hij).ne]
  rw [← LinearMap.det_toMatrix',Matrix.det_of_lowerTriangular _ ht]
  apply Finset.prod_eq_one
  intro i _
  dsimp only [A]
  rw [LinearMap.toMatrix'_apply]
  cases i using Fin.cases with
  | zero => simp
  | succ i => simp [(hp i).ne]

def anchored (hp : ∀ i, p i < i.succ) : Vector k ≃ₗ[ℝ] Vector k :=
  (anchor p).equivOfDetNeZero (by rw [anchor_det hp];exact one_ne_zero)

theorem anchor_preserving (hp : ∀ i, p i < i.succ) : MeasurePreserving (anchored hp) := by
  refine ⟨(anchored hp).continuous_of_finiteDimensional.measurable,?_⟩
  change Measure.map (anchor p) volume = volume
  rw [map_linearMap_volume_pi_eq_smul_volume_pi (by rw [anchor_det hp];exact one_ne_zero)]
  simp [anchor_det hp]

theorem forward (i : Fin k) : i.castSucc < i.succ := by simp

def gaps (k : ℕ) : Vector k ≃ₗ[ℝ] Vector k := anchored forward

def offsets (k : ℕ) : Vector k ≃ₗ[ℝ] Vector k :=
  anchored (p:=fun _ => 0) (fun i => Fin.succ_pos i)

theorem preserving (k : ℕ) : MeasurePreserving (Prod.map (gaps k) (offsets k)) :=
  (anchor_preserving forward).prod (anchor_preserving (p:=fun _ => 0) (fun i => Fin.succ_pos i))

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
