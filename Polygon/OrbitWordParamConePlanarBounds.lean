import Polygon.OrbitWordParamConePlanarQuadratic
import Polygon.OrbitWordParamConePlanarCoefficients

/-! # Uniform square-root symbol estimates for every distance derivative -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Panel

variable {u v : Coeff} {D ξ L : ℝ}

lemma Smooth.locus (hu : Smooth b u) (hD : 0 < D) :
    ContinuousOn (fun t => u t D) (Icc 0 b) := by
  intro t ht
  exact ((hu (t,D) ⟨ht,hD⟩).continuousAt.comp
    (f:=fun z => (z,D)) (by fun_prop)).continuousWithinAt

def tangent (u : Coeff) : Coeff := fun t D => deriv (fun z => u z D) t

lemma Smooth.tangent {u : Coeff} (hu : Smooth b u) : Smooth b (tangent u) := by
  intro z hz
  have h : ContDiffAt ℝ ∞ (Function.uncurry (fun D t => u t D)) z.swap :=
    (hu z hz).comp (f:=fun q : ℝ × ℝ => (q.2,q.1)) z.swap (show ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => (q.2,q.1)) z.swap by fun_prop)
  exact (partial_smooth h).comp (f:=fun q : ℝ × ℝ => (q.2,q.1)) z (by fun_prop)

lemma Smooth.bounded (ha : 0 < a) (hu : Smooth b u) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc 0 b, ∀ d ∈ Icc a L, ‖u t d‖ ≤ C := by
  have hc : ContinuousOn (Function.uncurry u) (Icc 0 b ×ˢ Icc a L) :=
    fun z hz => (hu z ⟨hz.1,ha.trans_le hz.2.1⟩).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  exact ⟨|C|,abs_nonneg _,fun t ht d hd => (hC (t,d) ⟨ht,hd⟩).trans (le_abs_self _)⟩

lemma scaled_part (hb : 0 ≤ b) (hv : Smooth b v) (hD : 0 < D)
    {C H : ℝ} (hC : 0 ≤ C) (hH : 0 ≤ H)
    (hv₀ : ∀ t ∈ Icc 0 b, ‖v t D‖ ≤ C)
    (hv₁ : ∀ t ∈ Icc 0 b, ‖tangent v t D‖ ≤ H) (ξ : ℝ) :
    ‖∫ t in (0:ℝ)..b, v t D * (ξ * quadratic ξ t)‖ ≤ (C+H*b) * (2*√|ξ|) := by
  let F := fun t => (ξ:ℂ)*primitive ξ t
  have hh (t : ℝ) : HasDerivAt F (ξ*quadratic ξ t) t :=
    (primitive_deriv ξ t).const_mul (ξ:ℂ)
  have he : ∀ t ∈ uIcc (0:ℝ) b, HasDerivAt (fun y => v y D) (tangent v t D) t := by
    rw [uIcc_of_le hb]
    intro t ht
    exact ((hv (t,D) ⟨ht,hD⟩).comp t (f:=fun y => (y,D))
      (by fun_prop)).differentiableAt (by simp) |>.hasDerivAt
  have hc : ContinuousOn (fun t => tangent v t D) (uIcc (0:ℝ) b) := by
    rw [uIcc_of_le hb];exact hv.tangent.locus hD
  have hi := intervalIntegral.integral_mul_deriv_eq_deriv_mul he (fun t _ => hh t)
    hc.intervalIntegrable
    ((continuous_const.mul (quadratic_cont ξ)).intervalIntegrable _ _)
  have hF (t : ℝ) (ht : 0 ≤ t) : ‖F t‖ ≤ 2*√|ξ| := by
    unfold F
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact primitive_scaled ξ ht
  have hd : ‖∫ t in (0:ℝ)..b, tangent v t D * F t‖ ≤ H*(2*√|ξ|)*b := by
    have h : ∀ t ∈ uIoc (0:ℝ) b, ‖tangent v t D * F t‖ ≤ H*(2*√|ξ|) := by
      rw [uIoc_of_le hb]
      intro t ht
      rw [norm_mul]
      exact mul_le_mul (hv₁ t (Ioc_subset_Icc_self ht)) (hF t ht.1.le) (norm_nonneg _) hH
    simpa [abs_of_nonneg hb] using intervalIntegral.norm_integral_le_of_norm_le_const h
  have h₀ : F 0 = 0 := by simp [F,primitive]
  rw [hi,h₀,mul_zero,sub_zero]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul]
  have hE := mul_le_mul (hv₀ b ⟨hb,le_rfl⟩) (hF b hb) (norm_nonneg _) hC
  exact (add_le_add hE hd).trans_eq (by ring)

lemma radial_bound (ha : 0 < a) (hb : 0 ≤ b) (hu : Smooth b u) (hv : Smooth b v) (L : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Icc a L, ∀ ξ : ℝ, ‖radialInt b u v ξ D‖ ≤ C*(1+√|ξ|) := by
  obtain ⟨A,hA,hu'⟩ := hu.bounded ha L
  obtain ⟨B,hB,hv'⟩ := hv.bounded ha L
  obtain ⟨H,hH,hk⟩ := hv.tangent.bounded ha L
  refine ⟨A*b + (B+H*b)*2,by positivity,fun D hd ξ => ?_⟩
  have hD := ha.trans_le hd.1
  have h₁ : ContinuousOn (fun t => u t D * quadratic ξ t) (uIcc (0:ℝ) b) := by
    rw [uIcc_of_le hb]
    exact (hu.locus hD).mul (quadratic_cont ξ).continuousOn
  have h₂ : ContinuousOn (fun t => v t D * (ξ * quadratic ξ t)) (uIcc (0:ℝ) b) := by
    rw [uIcc_of_le hb]
    exact (hv.locus hD).mul (continuous_const.mul (quadratic_cont ξ)).continuousOn
  have he : radialInt b u v ξ D =
      (∫ t in (0:ℝ)..b, u t D * quadratic ξ t) +
      ∫ t in (0:ℝ)..b, v t D * (ξ * quadratic ξ t) := by
    rw [← intervalIntegral.integral_add h₁.intervalIntegrable h₂.intervalIntegrable,
      intervalIntegral.integral_of_le hb,radialInt]
    apply integral_congr_ae
    filter_upwards with t
    unfold radial quadratic
    ring
  have h₃ : ‖∫ t in (0:ℝ)..b, u t D * quadratic ξ t‖ ≤ A*b := by
    have h : ∀ t ∈ uIoc (0:ℝ) b, ‖u t D * quadratic ξ t‖ ≤ A := by
      rw [uIoc_of_le hb]
      intro t ht
      rw [norm_mul,quadratic,norm_phase,mul_one]
      exact hu' t (Ioc_subset_Icc_self ht) D hd
    simpa [abs_of_nonneg hb] using intervalIntegral.norm_integral_le_of_norm_le_const h
  rw [he]
  refine (norm_add_le _ _).trans ((add_le_add h₃ (scaled_part hb hv hD hB hH
    (fun t ht => hv' t ht D hd) (fun t ht => hk t ht D hd) ξ)).trans ?_)
  linarith [show 0 ≤ A*b*√|ξ| by positivity,show 0 ≤ B+H*b by positivity]

end Slab.Panel

theorem Slab.distance_symbol (W : Slab) (ha : 0 < a) (L : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ D ∈ Icc a L, ∀ ξ : ℝ,
      ‖iteratedDeriv j (fun d => W.planeAmplitude d ξ) D‖ ≤ C*(1+√|ξ|) := by
  obtain ⟨u,v,hu,hv,he⟩ := W.distance_derivatives j
  obtain ⟨C,hC,hc⟩ := Slab.Panel.radial_bound ha (sqrt_nonneg W.hi) hu hv L
  refine ⟨C,hC,fun D hd ξ => ?_⟩
  rw [he ξ D (ha.trans_le hd.1)]
  exact hc D hd ξ


end Polygon.Transfer.NormalForm.Cone
