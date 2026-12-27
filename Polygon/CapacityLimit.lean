import Polygon.CapacityGap
import Polygon.CapacityTrace

/-! From inverse eigenvalue trace estimates to normalized physical shifts. -/
noncomputable section
namespace Polygon.Capacity
open Filter Finset
open scoped Topology

variable {x y : ℕ → ℕ → ℝ} {z E : ℕ → ℝ} {J : Finset ℕ} {Λ : ℝ}

private lemma weighted_limit {u v : ℕ → ℕ → ℝ} {a b : ℝ}
    (hu : ∀ i j, 0 ≤ u i j)
    (ha : Tendsto (fun i => ∑ j ∈ J, u i j) atTop (𝓝 a))
    (hb : ∀ j ∈ J, Tendsto (fun i => v i j) atTop (𝓝 b)) :
    Tendsto (fun i => ∑ j ∈ J, v i j * u i j) atTop (𝓝 (b*a)) := by
  have h (j : ℕ) (hj : j ∈ J) :
      Tendsto (fun i => v i j * u i j - b * u i j) atTop (𝓝 0) := by
    have ht := ((hb j hj).sub_const b).abs.mul ha
    rw [sub_self,abs_zero,zero_mul] at ht
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    refine squeeze_zero (fun i => abs_nonneg _) (fun i => ?_) ht
    rw [Function.comp_apply,← sub_mul, abs_mul, abs_of_nonneg (hu i j)]
    exact mul_le_mul_of_nonneg_left
      (single_le_sum (f := u i) (fun k _ => hu i k) hj) (abs_nonneg _)
  have hh := (tendsto_finsetSum J h).add (ha.const_mul b)
  simpa only [sum_const_zero, zero_add, sum_sub_distrib, ← mul_sum, sub_add_cancel] using hh

lemma Spectra.from_inverse (S : Spectra x y z) (hE : ∀ i, 0 < E i)
    (hΛ : 0 < Λ) (hJ : ∀ j ∈ J, z j = Λ) {a : ℝ}
    (ha : Tendsto (fun i => (∑ j ∈ J, ((x i j)⁻¹ - (y i j)⁻¹)) / E i)
      atTop (𝓝 (a/Λ^2))) :
    Tendsto (fun i => (∑ j ∈ J, (y i j - x i j)) / E i) atTop (𝓝 a) := by
  let u (i j : ℕ) := ((x i j)⁻¹ - (y i j)⁻¹) / E i
  have hu (i j : ℕ) : 0 ≤ u i j :=
    div_nonneg (sub_nonneg.mpr (inv_anti₀ (S.xpos i j) (S.nested i j))) (hE i).le
  have hs : Tendsto (fun i => ∑ j ∈ J, u i j) atTop (𝓝 (a/Λ^2)) := by
    simpa only [sum_div,u] using ha
  have hb (j : ℕ) (hj : j ∈ J) :
      Tendsto (fun i => x i j*y i j) atTop (𝓝 (Λ^2)) := by
    simpa only [hJ j hj, sq] using (S.xlim j).mul (S.ylim j)
  have ht := weighted_limit hu hs hb
  rw [mul_div_cancel₀ _ (ne_of_gt (sq_pos_of_pos hΛ))] at ht
  apply ht.congr'
  filter_upwards with i
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  have hx := (S.xpos i j).ne'
  have hy := (S.ypos i j).ne'
  unfold u
  rw [← mul_div_assoc]
  congr 1
  field_simp

variable {H V : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (P : ∀ i, Pair H V (x i) (y i)) {q : ℕ → ℝ}

lemma diagonal_limit (S : Spectra x y z)
    (hJ : ∀ j ∈ J, z j = Λ)
    (hq : ∀ j ∈ J, Tendsto (fun i => (P i).energy j / E i) atTop (𝓝 (q j))) :
    Tendsto (fun i => (∑ j ∈ J, (P i).diag j) / E i) atTop (𝓝 ((∑ j ∈ J, q j)/Λ^2)) := by
  simp only [sum_div]
  apply tendsto_finsetSum
  intro j hj
  rw [← hJ j hj]
  have h := (hq j hj).div ((S.xlim j).pow 2) (ne_of_gt (sq_pos_of_pos (S.zpos j)))
  apply h.congr'
  filter_upwards with i
  change (P i).energy j / E i / (x i j)^2 = _
  rw [(P i).energy_eq, mul_div_assoc, mul_div_cancel_left₀ _
    (ne_of_gt (sq_pos_of_pos (S.xpos i j)))]

/-- The normalized trace perturbation on a multiplicity block is the sum
of the normalized projection energies. No choice of eigenbasis on the
perturbed inner domain enters the limit. -/
theorem cluster_energy (S : Spectra x y z)
    (hD : Tendsto (fun i => ‖(P i).D‖) atTop (𝓝 0)) (hE : ∀ i, 0 < E i)
    (hj : ∃ j, z j = Λ) (hJ : ∀ j, j ∈ J ↔ z j = Λ)
    (hq : ∀ j ∈ J, Tendsto (fun i => (P i).energy j / E i) atTop (𝓝 (q j))) :
    Tendsto (fun i => (∑ j ∈ J, (y i j - x i j)) / E i) atTop (𝓝 (∑ j ∈ J, q j)) := by
  have hΛ : 0 < Λ := by obtain ⟨j,rfl⟩ := hj; exact S.zpos j
  have hJ' (j) := (hJ j).mp
  refine S.from_inverse hE hΛ hJ' ?_
  obtain ⟨M,hM,hb⟩ := S.bound
  obtain ⟨δ,hδ,hg⟩ := S.gaps hΛ hJ hj
  have hd := diagonal_limit P S hJ' hq
  let a (i : ℕ) := (∑ j ∈ J, ((x i j)⁻¹ - (y i j)⁻¹)) / E i
  let c (i : ℕ) := (∑ j ∈ J, (P i).diag j) / E i
  have herr : Tendsto (fun i => a i - c i) atTop (𝓝 0) := by
    have ht := (((hD.mul hd).div_const δ).const_mul M)
    rw [zero_mul, zero_div, mul_zero] at ht
    apply squeeze_zero_norm' _ ht
    filter_upwards [hb,hg] with i hi hg'
    unfold a c
    rw [Real.norm_eq_abs,← sub_div,abs_div,abs_of_pos (hE i)]
    refine (div_le_div_of_nonneg_right ((P i).trace_bound J hM hδ hi hg') (hE i).le).trans_eq ?_
    ring
  simpa only [a,c,sub_add_cancel,zero_add] using herr.add hd

end Polygon.Capacity

