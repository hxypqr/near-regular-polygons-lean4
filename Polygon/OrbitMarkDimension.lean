import Polygon.OrbitMarkSpace

/-! # The dimension of the marked slice -/

noncomputable section
namespace Polygon
namespace OrbitMark
open Module Finset

variable {n : ℕ}

def constraints (n : ℕ) : Lists n →ₗ[ℝ] Plane × ℝ where
  toFun x := (∑ i, x i, ∑ i, inner ℝ (J (vertex n i)) (x i))
  map_add' x y := by simp only [PiLp.add_apply,inner_add_right,sum_add_distrib,Prod.mk_add_mk]
  map_smul' r x := by
    simp only [PiLp.smul_apply,inner_smul_right,← smul_sum,← mul_sum]
    rfl

theorem constraints_ker (n : ℕ) : LinearMap.ker (constraints n) = space n := by
  ext x
  change ((∑ i, x i), ∑ i, inner ℝ (J (vertex n i)) (x i)) = (0:Plane × ℝ) ↔
    (∑ i, x i) = 0 ∧ (∑ i, inner ℝ (J (vertex n i)) (x i)) = 0
  exact Prod.mk.injEq .. |>.to_iff

theorem constraints_onto (hn : 3 ≤ n) : Function.Surjective (constraints n) := by
  rintro ⟨x,t⟩
  have hp : (n:ℝ) ≠ 0 := by positivity
  have hr := radius_pos hn
  have hz : ∑ i, J (vertex n i) = 0 := by rw [← map_sum,vertex_sum hn,map_zero]
  let a := t / ((n:ℝ)*(radius n)^2)
  let v := fun i => (n:ℝ)⁻¹ • x + a • J (vertex n i)
  refine ⟨WithLp.toLp 2 v,Prod.ext ?_ ?_⟩
  · change ∑ i, v i = x
    simp only [v,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,← smul_sum,hz,
      smul_zero,add_zero,← Nat.cast_smul_eq_nsmul ℝ,smul_inv_smul₀ hp]
  · change ∑ i, inner ℝ (J (vertex n i)) (v i) = t
    simp only [v,inner_add_right,sum_add_distrib,← sum_inner,hz,inner_zero_left,zero_add]
    simp only [inner_smul_right,real_inner_self_eq_norm_sq,J_norm,vertex_norm hn,sum_const,card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    unfold a
    field_simp

theorem dimension (hn : 3 ≤ n) : finrank ℝ (space n) = 2*n-3 := by
  have h := (constraints n).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (constraints_onto hn),constraints_ker] at h
  have he : finrank ℝ (Lists n) = n*2 := by
    rw [show finrank ℝ (Lists n) = _ from
      (WithLp.linearEquiv 2 ℝ (Fin n → Plane)).finrank_eq,Module.finrank_pi_fintype]
    simp [Plane]
  rw [he] at h
  simp [Module.finrank_prod,Plane] at h
  omega

end OrbitMark
end Polygon
