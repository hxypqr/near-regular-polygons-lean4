import Polygon.HeatSampleBasis

/-! # Full rank of factored heat observations at generic times

At the dimension of the invariant coordinate space, the generic
observation rows detect every unit vector in that space. This gives
injectivity of the derivative independently of the choice of factor. -/
noncomputable section
namespace Polygon.HeatSample
open Set MeasureTheory OrbitFactor CornerRate Filter

lemma Good.injective_pi {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ → E →L[ℝ] ℝ} {m : ℕ} {t : Fin m → ℝ} (h : Good univ a t)
    (ht : ∀ i, 0 < t i) :
    Function.Injective (ContinuousLinearMap.pi (fun i => a (t i))) := by
  intro u v huv
  by_contra hne
  have hs : u - v ≠ 0 := sub_ne_zero.mpr hne
  have hu : ‖‖u - v‖⁻¹ • (u - v)‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),inv_mul_cancel₀]
    exact norm_ne_zero_iff.mpr hs
  apply h ht _ (mem_univ _) hu
  intro i
  have he : a (t i) u = a (t i) v := congrFun huv i
  rw [map_smul,map_sub,he,sub_self,smul_zero]

variable {n : ℕ} [NeZero n] {R : Body} {ι : Type} [Fintype ι]

theorem ae_full_basis (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    {m : ℕ} (hm : Fintype.card ι = m) :
    ∀ᵐ t : Fin m → ℝ ∂volume, Function.Injective t ∧
      ((∀ i, 0 < t i) → ∀ F : (ι → ℝ) → Fin m → ℝ,
        (∀ i, HasStrictFDerivAt (fun u => F u i)
          ((Tail.marked_estimates hn hR).marked.fullRow A (t i)) 0) →
        Function.Injective (fderiv ℝ F 0)) := by
  have hd : Module.finrank ℝ (Row ι) = m := Tri.row_card.trans hm
  have h := ae_good (fun _ ht => time_analytic hn hR A ht) gen.span isClosed_univ
    (fun _ _ _ _ => mem_univ _) (thin_univ hd)
  filter_upwards [h,ae_injective m] with t hg hi
  refine ⟨hi,?_⟩
  intro ht F hF
  have hf := (hasFDerivAt_pi (φ:=fun i u => F u i)).mpr
    (fun i => (hF i).hasFDerivAt)
  rw [hf.fderiv]
  exact hg.injective_pi ht

end Polygon.HeatSample
