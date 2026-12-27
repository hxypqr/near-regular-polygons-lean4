import Polygon.OrbitMetricStability

/-! # Restoring the fixed subspace by averaging

The fixed part of a vector is its Reynolds average. The other part has
average zero. Polynomial generation bounds both the coordinates of the
fixed part and the generators of the moving part, so the estimate works
for an arbitrary fixed subspace and an arbitrary generating list.
-/

noncomputable section
namespace Polygon
namespace OrbitMetric
open Finset

variable {G V ι : Type} [Group G] [Fintype G] [Fintype ι]
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable (ρ : G →* (V →ₗ[ℝ] V)) (p : ι → V → ℝ) {n : ℕ}

def avg : V →ₗ[ℝ] V := (Fintype.card G : ℝ)⁻¹ • ∑ g, ρ g
def move : V →ₗ[ℝ] V := LinearMap.id - avg ρ

theorem avg_apply (x : V) :
    avg ρ x = (Fintype.card G : ℝ)⁻¹ • ∑ g, ρ g x := by
  simp [avg,LinearMap.sum_apply]

theorem move_apply (x : V) : move ρ x = x - avg ρ x := rfl

theorem avg_fixed (a : G) (x : V) : ρ a (avg ρ x) = avg ρ x := by
  rw [avg_apply,map_smul,map_sum]
  have he : ∑ i : G, ρ (a*i) x = ∑ i : G, ρ i x :=
    Equiv.sum_comp (Equiv.mulLeft a) (fun g => ρ g x)
  simp only [map_mul,Module.End.mul_apply] at he
  rw [he]

theorem avg_invariant (a : G) (x : V) : avg ρ (ρ a x) = avg ρ x := by
  rw [avg_apply,avg_apply]
  have he : ∑ i : G, ρ (i*a) x = ∑ i : G, ρ i x :=
    Equiv.sum_comp (Equiv.mulRight a) (fun g => ρ g x)
  simp only [map_mul,Module.End.mul_apply] at he
  rw [he]

theorem move_equivariant (a : G) (x : V) : move ρ (ρ a x) = ρ a (move ρ x) := by
  rw [move_apply,move_apply,map_sub,avg_fixed,avg_invariant]

theorem move_sum (x : V) : ∑ g : G, ρ g (move ρ x) = 0 := by
  have hc : (Fintype.card G : ℝ) ≠ 0 := by positivity
  simp only [move_apply,map_sub,avg_fixed,sum_sub_distrib,sum_const,card_univ,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [avg_apply,smul_inv_smul₀ hc,sub_self]

theorem avg_norm (ho : Orthogonal ρ) (x : V) : ‖avg ρ x‖ ≤ ‖x‖ := by
  have hc : 0 < (Fintype.card G : ℝ) := by positivity
  rw [avg_apply,norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ hc]
  apply (norm_sum_le _ _).trans
  unfold Orthogonal at ho
  simp only [ho,sum_const,card_univ,nsmul_eq_mul,le_refl]

theorem move_norm (ho : Orthogonal ρ) (x : V) (hx : ‖x‖ ≤ 1/2) : ‖move ρ x‖ ≤ 1 := by
  rw [move_apply]
  exact (norm_sub_le _ _).trans (by linarith [avg_norm ρ ho x])

variable [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
private theorem precomp {f : V → ℝ} (hf : f ∈ polys V) (L : V →ₗ[ℝ] V) :
    (fun x => f (L x)) ∈ polys V := by
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨K,rfl⟩ := hx
    exact Algebra.subset_adjoin (Set.mem_range_self (K.comp L))
  | algebraMap r => exact (polys V).algebraMap_mem r
  | add _ _ _ _ hi hj => exact (polys V).add_mem hi hj
  | mul _ _ _ _ hi hj => exact (polys V).mul_mem hi hj

theorem fixed_bound (hp : Generates ρ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖avg ρ x - avg ρ y‖ ≤ C * gap p x y := by
  obtain ⟨S,c,hc,hs⟩ := directions Unit V
  have hf (v : V) : (fun x => inner ℝ v (avg ρ x)) ∈ Algebra.adjoin ℝ (Set.range p) := by
    apply hp.2
    · exact Algebra.subset_adjoin (Set.mem_range_self ((innerₗ V v).comp (avg ρ)))
    · intro g x
      rw [avg_invariant]
  choose M hM hm using fun v => generated_lipschitz p hp.1 (hf v)
  let A := (∑ v ∈ S, M v) + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (sum_nonneg fun v _ => hM v) one_pos
  refine ⟨A/c,by positivity,fun x y hx hy => ?_⟩
  by_cases hz : avg ρ x - avg ρ y = 0
  · rw [hz,norm_zero]
    exact mul_nonneg (by positivity) (gap_nonneg _ _ _)
  obtain ⟨v,hv,hv'⟩ := hs (fun _ => avg ρ x - avg ρ y) (fun _ => hz)
  have ht := hv' ()
  rw [inner_sub_right] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
  exact (ht.trans (hm v x y hx hy)).trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (fun v _ => hM v) hv).trans (le_add_of_nonneg_right zero_le_one))
      (gap_nonneg _ _ _))

theorem moving_bound (hp : Generates ρ p) (hi : ∀ i g z, p i (ρ g z) = p i z) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 →
      gap p (move ρ x) (move ρ y) ≤ C * gap p x y := by
  have hf (i : ι) : (fun x => p i (move ρ x)) ∈ Algebra.adjoin ℝ (Set.range p) := by
    apply hp.2 _ (precomp (hp.1 i) _)
    intro g z
    rw [move_equivariant,hi]
  choose M hM hm using fun i => generated_lipschitz p hp.1 (hf i)
  let A := (∑ i, M i) + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => hM i) one_pos
  refine ⟨A,hA,fun x y hx hy => ?_⟩
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hA.le (gap_nonneg p x y))).mpr
  intro i
  rw [Real.norm_eq_abs]
  exact (hm i x y hx hy).trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (fun j _ => hM j) (mem_univ i)).trans (le_add_of_nonneg_right zero_le_one))
      (gap_nonneg _ _ _))

/-- Generator stability on the full space (Lemma on the orbit metric).
No condition on the dimension of the fixed locus is necessary. -/
theorem generator_stability (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ)
    (hp : Generates ρ p) (hi : ∀ i g z, p i (ρ g z) = p i z) (hd : Degrees p n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x‖ ≤ 1/2 → ‖y‖ ≤ 1/2 →
      ∃ g : G, ‖x - ρ g y‖^n ≤ C * gap p x y := by
  obtain ⟨A,hA,ha⟩ := stability_of_zero ρ p hc ho hp hd
  obtain ⟨B,hB,hb⟩ := fixed_bound ρ p hp
  obtain ⟨D,hD,hd'⟩ := moving_bound ρ p hp hi
  have hn : 1 ≤ n := by have := Fintype.card_pos (α := G); omega
  refine ⟨2^n * max B (A*D),by positivity,fun x y hx hy => ?_⟩
  obtain ⟨g,hg⟩ := ha (move ρ x) (move ρ y) (move_sum ρ x)
    (move_norm ρ ho x hx) (move_norm ρ ho y hy)
  have hx' : ‖x‖ ≤ 1 := by linarith
  have hy' : ‖y‖ ≤ 1 := by linarith
  let U := avg ρ x - avg ρ y
  let W := move ρ x - ρ g (move ρ y)
  have hU : ‖U‖ ≤ 1 := (norm_sub_le _ _).trans (by
    linarith [avg_norm ρ ho x,avg_norm ρ ho y])
  have hU' : ‖U‖^n ≤ B * gap p x y := by
    refine le_trans ?_ (hb x y hx' hy')
    simpa using pow_le_pow_of_le_one (norm_nonneg _) hU hn
  have hW : ‖W‖^n ≤ (A*D)*gap p x y := by
    rw [mul_assoc]
    exact hg.trans (mul_le_mul_of_nonneg_left (hd' _ _ hx' hy') hA.le)
  have he : x - ρ g y = U + W := by
    unfold U W
    rw [move_apply,move_apply,map_sub,avg_fixed]
    abel
  refine ⟨g,?_⟩
  rw [he]
  have h : ‖U+W‖ ≤ 2 * max ‖U‖ ‖W‖ := by
    rw [two_mul]
    exact (norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_right _ _))
  apply (pow_le_pow_left₀ (norm_nonneg _) h n).trans
  rw [mul_pow,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total ‖U‖ ‖W‖ with h|h
  · rw [max_eq_right h]
    exact hW.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (gap_nonneg _ _ _))
  · rw [max_eq_left h]
    exact hU'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (gap_nonneg _ _ _))

theorem minimum (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ)
    (hp : Generates ρ p) (hi : ∀ i g z, p i (ρ g z) = p i z) (hd : Degrees p n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x‖ ≤ 1/2 → ‖y‖ ≤ 1/2 →
      (univ.inf' univ_nonempty (fun g : G => ‖x - ρ g y‖))^n ≤ C * gap p x y := by
  obtain ⟨C,hC,h⟩ := generator_stability ρ p hc ho hp hi hd
  refine ⟨C,hC,fun x y hx hy => ?_⟩
  obtain ⟨g,hg⟩ := h x y hx hy
  have hn : 0 ≤ univ.inf' univ_nonempty (fun g : G => ‖x - ρ g y‖) :=
    le_inf' _ _ (fun _ _ => norm_nonneg _)
  exact (pow_le_pow_left₀ hn (inf'_le _ (mem_univ g)) n).trans hg

/-- Version with generator coordinates read from a normed data space.
In particular the estimate is independent of choosing the sup norm or
Euclidean norm for that space. -/
theorem readout {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hc : Fintype.card G = 2*n) (ho : Orthogonal ρ)
    (hp : Generates ρ p) (hi : ∀ i g z, p i (ρ g z) = p i z) (hd : Degrees p n)
    (F : V → E) (L : ι → E →L[ℝ] ℝ) (hL : ∀ i x, p i x = L i (F x)) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y, ‖x‖ ≤ 1/2 → ‖y‖ ≤ 1/2 →
      ∃ g : G, ‖x - ρ g y‖^n ≤ C * ‖F x - F y‖ := by
  obtain ⟨C,hC,h⟩ := generator_stability ρ p hc ho hp hi hd
  let M := (∑ i, ‖L i‖) + 1
  have hM : 0 < M := add_pos_of_nonneg_of_pos (sum_nonneg fun _ _ => norm_nonneg _) one_pos
  refine ⟨C*M,mul_pos hC hM,fun x y hx hy => ?_⟩
  obtain ⟨g,hg⟩ := h x y hx hy
  refine ⟨g,hg.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC.le
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg hM.le (norm_nonneg _))).mpr
  intro i
  rw [hL,hL,← map_sub]
  exact ((L i).le_opNorm _).trans (mul_le_mul_of_nonneg_right
    ((single_le_sum (f := fun j => ‖L j‖) (fun _ _ => norm_nonneg _) (mem_univ i)).trans
      (le_add_of_nonneg_right zero_le_one)) (norm_nonneg _))

end OrbitMetric
end Polygon
