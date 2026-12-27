import Mathlib

/-! # Substitution of matrices into an analytic germ

Expand each continuous multilinear coefficient on an orthonormal basis
and multiply the assigned operators in word order. No commutation is
required. On a common eigenvector this evaluates the original scalar
germ. The loss in convergence radius depends only on the dimension.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Module Finset
open scoped ENNReal NNReal

variable {V I : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Fintype I]
  (b : OrthonormalBasis I ℝ V)
  (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] [Nontrivial W]

abbrev Op (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W] := W →L[ℝ] W

section Algebra
variable (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [NormOneClass A]

def word {k : ℕ} (u : Fin k → I) : (I → A) [×k]→L[ℝ] A :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ k A).compContinuousLinearMap
    (fun j => ContinuousLinearMap.proj (u j))

theorem norm_word {k : ℕ} (u : Fin k → I) : ‖word A u‖ ≤ 1 := by
  refine ContinuousMultilinearMap.opNorm_le_bound zero_le_one (fun m => ?_)
  change ‖ContinuousMultilinearMap.mkPiAlgebraFin ℝ k A (fun j => m j (u j))‖ ≤ _
  exact ContinuousMultilinearMap.le_mul_prod_of_opNorm_le_of_le
    ContinuousMultilinearMap.norm_mkPiAlgebraFin.le (fun j => norm_le_pi_norm _ _)

def lift (p : FormalMultilinearSeries ℝ V ℝ) :
    FormalMultilinearSeries ℝ (I → A) A :=
  fun k => ∑ u : Fin k → I, p k (b ∘ u) • word A u

theorem norm_lift (p : FormalMultilinearSeries ℝ V ℝ) (k : ℕ) :
    ‖lift b A p k‖ ≤ (Fintype.card I : ℝ)^k * ‖p k‖ := by
  have h (u : Fin k → I) : ‖p k (b ∘ u) • word A u‖ ≤ ‖p k‖ := by
    refine (ContinuousMultilinearMap.opNorm_smul_le (p k (b ∘ u)) (word A u)).trans ?_
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_word A u)).trans ?_
    simpa only [Function.comp_apply,OrthonormalBasis.norm_eq_one,prod_const_one,mul_one] using (p k).le_opNorm (b ∘ u)
  unfold lift
  refine (norm_sum_le_of_le (f := fun u : Fin k → I => p k (b ∘ u) • word A u)
    (n := fun _ => ‖p k‖) univ (fun u _ => h u)).trans ?_
  simp [nsmul_eq_mul]

theorem lift_radius {p : FormalMultilinearSeries ℝ V ℝ} (hp : 0 < p.radius) :
    0 < (lift b A p).radius := by
  obtain ⟨r,hr,hr'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  obtain ⟨C,_,hC⟩ := p.norm_mul_pow_le_of_lt_radius hr'
  let s : ℝ≥0 := r / ((Fintype.card I : ℝ≥0) + 1)
  have hr'' := ENNReal.coe_pos.mp hr
  have hs : 0 < s := by unfold s; positivity
  refine (ENNReal.coe_pos.mpr hs).trans_le ((lift b A p).le_radius_of_bound C ?_)
  intro k
  have h : (Fintype.card I : ℝ) * s ≤ r := by
    simp only [s,NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one]
    rw [← mul_div_assoc,div_le_iff₀ (by positivity)]
    nlinarith [r.coe_nonneg]
  apply (mul_le_mul_of_nonneg_right (norm_lift b A p k)
    (pow_nonneg s.coe_nonneg k)).trans
  rw [mul_comm _ ‖p k‖,mul_assoc,← mul_pow]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (norm_nonneg _)).trans
    (hC k)

end Algebra

variable {W}

omit [Nontrivial W] [Fintype I] in
theorem word_eigen {T : I → Op W} {x : I → ℝ} {v : W}
    (h : ∀ i, T i v = x i • v) {k : ℕ} (u : Fin k → I) :
    word (Op W) u (fun _ => T) v = (∏ j, x (u j)) • v := by
  simp only [word,ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousLinearMap.proj_apply,ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ,List.prod_cons,mul_apply_eq_comp,ih (fun j => u j.succ),
      map_smul,h,Fin.prod_univ_succ,smul_smul,mul_comm]

omit [Nontrivial W] in
theorem lift_eigen (p : FormalMultilinearSeries ℝ V ℝ)
    {T : I → Op W} {x : V} {v : W}
    (h : ∀ i, T i v = b.toBasis.coord i x • v) (k : ℕ) :
    lift b (Op W) p k (fun _ => T) v = p k (fun _ => x) • v := by
  have he : p k (fun _ => x) =
      ∑ u : Fin k → I, (∏ j, b.toBasis.coord (u j) x) * p k (b ∘ u) := by
    have hsum : ∑ i, b.toBasis.coord i x • b i = x := b.toBasis.sum_repr x
    calc
      _ = p k (fun _ => ∑ i, b.toBasis.coord i x • b i) := by rw [hsum]
      _ = _ := by
        rw [(p k).map_sum (α:=fun _ => I) (fun _ i => b.toBasis.coord i x • b i)]
        apply sum_congr rfl
        intro u _
        exact (p k).map_smul_univ (fun j => b.toBasis.coord (u j) x) (b ∘ u)
  rw [he,sum_smul]
  simp only [lift,_root_.sum_apply,smul_apply,word_eigen h,smul_smul]
  exact sum_congr rfl fun _ _ => by rw [mul_comm]

omit [Nontrivial W] in
theorem sum_eigen [CompleteSpace W] {p : FormalMultilinearSeries ℝ V ℝ} {f : V → ℝ}
    {r : ℝ≥0∞} (hf : HasFPowerSeriesOnBall f p 0 r)
    {T : I → Op W} {x : V} {v : W}
    (h : ∀ i, T i v = b.toBasis.coord i x • v)
    (hx : x ∈ Metric.eball 0 r) (ht : T ∈ Metric.eball 0 (lift b (Op W) p).radius) :
    (lift b (Op W) p).sum T v = f x • v := by
  have h₁ := (ContinuousLinearMap.apply ℝ W v).hasSum ((lift b (Op W) p).hasSum ht)
  have h₂ := (hf.hasSum hx).smul_const v
  rw [zero_add] at h₂
  change HasSum (fun k => lift b (Op W) p k (fun _ => T) v) _ at h₁
  simp only [lift_eigen b p h] at h₁
  exact h₁.unique h₂

end OrbitFactor
end Polygon
