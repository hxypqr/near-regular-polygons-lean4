import Polygon.OrbitWordParamCoordinates

/-! # Orthogonal diagonalization in the normal coordinates of a cyclic word -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
open Hexagon.Packet.Quadratic (plus minus plus_minus)
variable {k : ℕ}

def diagonal (k : ℕ) : V k →ₗ[ℝ] V k where
  toFun v
    | .inl i => v (.inl i)
    | .inr (.inl i) => plus (v (.inr (.inl i))) (v (.inr (.inr i)))
    | .inr (.inr i) => minus (v (.inr (.inl i))) (v (.inr (.inr i)))
  map_add' v w := by
    ext i
    rcases i with i|i|i <;> simp [plus,minus] <;> ring
  map_smul' c v := by
    ext i
    rcases i with i|i|i <;> simp [plus,minus] <;> ring

lemma diagonal_sq (v : V k) : diagonal k (diagonal k v) = v := by
  have hp : √2 ≠ 0 := by positivity
  have h : (√2)^2 = 2 := Real.sq_sqrt (by norm_num)
  ext i
  rcases i with i|i|i
  · rfl
  · simp only [diagonal,LinearMap.coe_mk,AddHom.coe_mk,plus,minus]
    field_simp
    rw [h]
    ring
  · simp only [diagonal,LinearMap.coe_mk,AddHom.coe_mk,plus,minus]
    field_simp
    rw [h]
    ring

def diagonalEquiv (k : ℕ) : V k ≃ₗ[ℝ] V k where
  toLinearMap := diagonal k
  invFun := diagonal k
  left_inv := diagonal_sq
  right_inv := diagonal_sq

theorem diagonal_det (k : ℕ) : |LinearMap.det (diagonal k)| = 1 := by
  apply (sq_eq_sq₀ (abs_nonneg _) zero_le_one).mp
  have he : (diagonal k).comp (diagonal k) = LinearMap.id :=
    LinearMap.ext diagonal_sq
  rw [sq_abs,sq,← LinearMap.det_comp,he,LinearMap.det_id,one_pow]

theorem diagonal_preserving (k : ℕ) : MeasurePreserving (diagonalEquiv k) := by
  refine ⟨(diagonalEquiv k).continuous_of_finiteDimensional.measurable,?_⟩
  change Measure.map (diagonal k) volume = volume
  have hn : LinearMap.det (diagonal k) ≠ 0 := abs_ne_zero.mp ((diagonal_det k).trans_ne one_ne_zero)
  rw [map_linearMap_volume_pi_eq_smul_volume_pi hn,abs_inv,diagonal_det]
  simp

theorem diagonal_Q (v : V k) :
    Q (diagonal k v) = (∑ i, v (.inl i) ^ 2)/2 +
      ∑ i : Fin k, v (.inr (.inl i)) * v (.inr (.inr i)) := by
  rw [Q,Fintype.sum_sum_type,Fintype.sum_sum_type,Finset.sum_div]
  simp only [sign,diagonal,LinearMap.coe_mk,AddHom.coe_mk,one_mul,neg_mul,neg_div,
    Finset.sum_neg_distrib,← sub_eq_add_neg,← Finset.sum_sub_distrib,plus_minus]

end Polygon.Transfer.NormalForm.Sectors.Longitudinal
