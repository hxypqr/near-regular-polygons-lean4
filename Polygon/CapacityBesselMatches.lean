import Polygon.CapacityBesselBasis

/-! Every continuous normalized arc trace automatically satisfies the
L¹ convergence in the definition of Matches. -/

noncomputable section
namespace Polygon.Capacity.Arc
open Real MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

def coeff (f : ℝ → ℝ) (n : ℕ) := moment f n / (π/2)

namespace Unit
open Square.Sine

lemma scale (f : ℝ → ℝ) :
    (∫ t in (0:ℝ)..π, f t) = π * ∫ t, f (π*t) ∂μ := by
  rw [μ, ← integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_comp_mul_left f pi_ne_zero,
    mul_zero, mul_one, smul_eq_mul, mul_inv_cancel_left₀ pi_ne_zero]

lemma scaled_mem {f : ℝ → ℝ} (hf : Continuous f) :
    MemLp (fun t => f (π*t)) 2 μ := by
  have hc : Continuous (fun t => f (π*t)) := by fun_prop
  obtain ⟨M,hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hc.continuousOn
  refine MemLp.of_bound hc.aestronglyMeasurable M ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hM t ⟨ht.1.le,ht.2.le⟩

lemma scale_basis (n : ℕ) (t : ℝ) : basis n (π*t) = wave (n+1) t := by
  rw [basis,wave,mul_assoc]

variable {f : ℝ → ℝ} {v : Space}

lemma scaled_coeff (hv : ⇑v =ᵐ[μ] fun t => f (π*t)) (n : ℕ) :
    coeff f n = 2 * ⟪e n,v⟫ := by
  rw [coeff,moment,scale,inner_e]
  have hi : (∫ t, f (π*t) * basis n (π*t) ∂μ) = ∫ t, v t * wave (n+1) t ∂μ := by
    apply integral_congr_ae
    filter_upwards [hv] with t ht
    rw [ht,scale_basis]
  rw [hi]
  field_simp

def partialSum (f : ℝ → ℝ) (N : ℕ) := ∑ i ∈ Finset.range N, coeff f i • e i

lemma partialSum_ae (f : ℝ → ℝ) (N : ℕ) :
    ⇑(partialSum f N) =ᵐ[μ] fun t => sineSum (coeff f) N (π*t) := by
  have ha : ∀ᵐ t ∂μ, ∀ i, (coeff f i • e i : Space) t = coeff f i * basis i (π*t) := by
    apply ae_all_iff.mpr
    intro i
    filter_upwards [Lp.coeFn_smul (coeff f i) (e i),e_ae i] with t ht ht'
    rw [ht,Pi.smul_apply,smul_eq_mul,ht',scale_basis]
  filter_upwards [Lp.coeFn_finsetSum (Finset.range N) (fun i => coeff f i • e i),ha]
    with t ht ha
  rw [partialSum,ht,Finset.sum_apply,sineSum]
  exact Finset.sum_congr rfl fun i _ => ha i

lemma scaled_l1 (hv : ⇑v =ᵐ[μ] fun t => f (π*t)) :
    Tendsto (fun N => ∫ t, |sineSum (coeff f) N (π*t) - f (π*t)| ∂μ) atTop (𝓝 0) := by
  have hs : Tendsto (partialSum f) atTop (𝓝 v) := by
    unfold partialSum
    simp_rw [scaled_coeff hv]
    exact (expansion v).tendsto_sum_nat
  have hb : Tendsto (fun N => ‖oneL‖ * ‖partialSum f N - v‖) atTop (𝓝 0) := by
    simpa using (hs.sub_const v).norm.const_mul ‖oneL‖
  apply squeeze_zero_norm _ hb
  intro N
  have he : (∫ t, |sineSum (coeff f) N (π*t) - f (π*t)| ∂μ) =
      ∫ t, ‖(partialSum f N - v : Space) t‖ ∂μ := by
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (partialSum f N) v, partialSum_ae f N,hv]
      with t ht ht' hh
    rw [ht,Pi.sub_apply,ht',hh,Real.norm_eq_abs]
  rw [he]
  exact l1_bound _

end Unit

theorem matches_coeff {f : ℝ → ℝ} (hf : Continuous f) : Matches (coeff f) f := by
  refine ⟨hf,?_⟩
  have hv := (Unit.scaled_mem hf).coeFn_toLp
  simp_rw [Unit.scale (fun t => |sineSum (coeff f) _ t - f t|)]
  simpa using (Unit.scaled_l1 hv).const_mul π

theorem matches_iff {a : ℕ → ℝ} {f : ℝ → ℝ} :
    Matches a f ↔ Continuous f ∧ ∀ n, moment f n = a n * (π/2) := by
  refine ⟨fun h => ⟨h.1,h.coefficient⟩,?_⟩
  rintro ⟨hf,h⟩
  have he : a = coeff f := by
    funext i
    rw [coeff,h,mul_div_cancel_right₀ _ (half_pos pi_pos).ne']
  rw [he]
  exact matches_coeff hf

end Polygon.Capacity.Arc
