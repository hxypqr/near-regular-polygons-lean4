import Polygon.OrbitSquareDomainFrame
import Polygon.CapacityZero

/-! Directional Green identity with smooth coefficients on a closed body. -/
noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Filter Tail.Physical Capacity.Dirichlet
open scoped ContDiff Topology RealInnerProductSpace

variable {R : Body} {g : Plane → ℝ}

private lemma global_parts (v : H R) (a : Plane) (hg : Trials.Smooth g) :
    (∫ p, g p * ⟪v.val.val p,a⟫) = -(∫ p, fderiv ℝ g p a * embed R v p) := by
  have hm : MemLp (fun p => g p • a) 2 volume :=
    (hg.cd.continuous.smul continuous_const).memLp_of_hasCompactSupport hg.cp.smul_right
  have hd : MemLp (fun p => fderiv ℝ g p a) 2 volume :=
    ((hg.cd.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply contDiff_const).continuous.memLp_of_hasCompactSupport
      ((hg.cp.fderiv ℝ).comp_left (g := fun L : Plane →L[ℝ] ℝ => L a) (by simp))
  let V : Strict.Vector := hm.toLp _
  let D : Strict.Scalar := hd.toLp _
  have h₁ (z : Strict.Vector) : ⟪z,V⟫ = ∫ p, g p * ⟪z p,a⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [show ⇑V =ᵐ[volume] (fun p => g p • a) from hm.coeFn_toLp] with p hp
    rw [hp, real_inner_smul_right]
  have h₂ (z : Strict.Scalar) : ⟪z,D⟫ = ∫ p, fderiv ℝ g p a * z p := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [show ⇑D =ᵐ[volume] (fun p => fderiv ℝ g p a) from hd.coeFn_toLp] with p hp
    rw [hp, Real.inner_apply,mul_comm]
  rw [← h₁, ← h₂]
  have hc : IsClosed {w : Strict.Pair | ⟪w.2,V⟫ = -⟪w.1,D⟫} :=
    isClosed_eq (by fun_prop) (by fun_prop)
  refine closure_minimal (s := (Strict.tests R : Set Strict.Pair)) ?_ hc
    (show (embed R v,v.val.val) ∈ Strict.H0 R from v.property)
  rintro _ ⟨u,hu,_,rfl⟩
  change ⟪(Strict.pair hu).2,V⟫ = -⟪(Strict.pair hu).1,D⟫
  rw [h₁, h₂]
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hu.cp hu.cd (by simp)
  obtain ⟨M,hM⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hg.cp hg.cd (by simp)
  have hi := LipschitzWith.integral_lineDeriv_mul_eq (μ := volume) hL hM hg.cp a
  have hu₁ : ⇑(Strict.pair hu).1 =ᵐ[volume] u := (Strict.scalar_mem hu).coeFn_toLp
  have hu₂ : ⇑(Strict.pair hu).2 =ᵐ[volume] Strict.grad u := (Strict.vector_mem hu).coeFn_toLp
  calc
    _ = ∫ p, lineDeriv ℝ u p a * g p := by
      apply integral_congr_ae
      filter_upwards [hu₂] with p hp
      rw [hp,← InnerProductSpace.toDual_apply_apply, Strict.grad,
        LinearIsometryEquiv.apply_symm_apply,(hu.cd.differentiable (by simp) p).lineDeriv_eq_fderiv,
        mul_comm]
    _ = _ := by
      rw [hi, ← integral_neg]
      apply integral_congr_ae
      filter_upwards [hu₁] with p hp
      rw [hp,(hg.cd.differentiable (by simp) p).lineDeriv_eq_fderiv,map_neg,neg_mul]

theorem directional_parts (v : H R) (a : Plane) (hg : ContDiff ℝ ∞ g) :
    (∫ p in R.pts, g p * ⟪v.val.val p,a⟫) =
      -(∫ p in R.pts, fderiv ℝ g p a * embed R v p) := by
  obtain ⟨A,hA⟩ := larger R
  obtain ⟨η,hη,_,hη₁⟩ := Strict.SimpleEnergy.cutoff R.compact hA
  have hv : Trials.Smooth (η * g) := ⟨hη.cd.mul hg,hη.cp.mul_right⟩
  have hz : (embed R v,v.val.val) ∈ Strict.H0 R := v.property
  rw [← integral_indicator R.compact.measurableSet, ← integral_indicator R.compact.measurableSet]
  calc
    _ = ∫ p, (η * g) p * ⟪v.val.val p,a⟫ := by
      apply integral_congr_ae
      filter_upwards [Strict.vanish_grad hz] with p hp
      by_cases h : p ∈ R.pts
      · rw [indicator_of_mem h,Pi.mul_apply,(hη₁ p h).1,one_mul]
      have h₀ : v.val.val p = 0 := hp (fun hi => h (interior_subset hi))
      rw [indicator_of_notMem h,h₀,inner_zero_left,mul_zero]
    _ = _ := by
      rw [global_parts v a hv]
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [Strict.vanish hz] with p hp
      by_cases h : p ∈ interior R.pts
      · have he : (η * g) =ᶠ[𝓝 p] g := by
          filter_upwards [mem_interior_iff_mem_nhds.mp h] with q hq
          rw [Pi.mul_apply,(hη₁ q hq).1,one_mul]
        rw [he.fderiv_eq,indicator_of_mem (interior_subset h)]
      have h₀ : embed R v p = 0 := hp h
      rw [h₀,mul_zero,indicator_mul_left,h₀,mul_zero]

end Polygon.Square.Domain
