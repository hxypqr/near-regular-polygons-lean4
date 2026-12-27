import Polygon.OrbitRoutePulseSeries

/-! # Actual bounded coefficients after averaging in the auxiliary variable -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Hexagon.Packet
open scoped ContDiff
variable {T d : ℝ} {U : Set Rays} {W : Slab}
variable {B : ℕ → Rays × ℝ → ℂ}

def moment (B : ℕ → Rays × ℝ → ℂ) (i : ℕ) (z : Rays) :=
  ∫ v in Ioc (0:ℝ) 1, Front.weight v • B i (z,v)

lemma moment_bound (hU : IsCompact U)
    (hB : ∀ i z, z ∈ U ×ˢ Icc (0:ℝ) 1 → ContDiffAt ℝ ∞ (B i) z) (i : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U, ‖moment B i z‖ ≤ M := by
  have hc : ContinuousOn (B i) (U ×ˢ Icc (0:ℝ) 1) :=
    fun z hz => (hB i z hz).continuousAt.continuousWithinAt
  obtain ⟨M,hM⟩ := (hU.prod isCompact_Icc).exists_bound_of_continuousOn hc
  have hw : Integrable Front.weight (volume.restrict (Ioc (0:ℝ) 1)) := Front.density.1
  refine ⟨π*max 0 M,by positivity,fun z hz => ?_⟩
  rw [moment,←Front.density.2,←integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.mul_const _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hp : 0 ≤ Front.weight v := by unfold Front.weight; positivity
  rw [norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left ((hM _ ⟨hz,Ioc_subset_Icc_self hv⟩).trans
    (le_max_right ..)) hp

lemma correction_eq (hB : ∀ i z, z ∈ U ×ˢ Icc (0:ℝ) 1 → ContDiffAt ℝ ∞ (B i) z)
    {z : Rays} (hz : z ∈ U) (k : ℕ) (q : ℝ) :
    correction B k z q = ∑ i ∈ Finset.range k, (Complex.I / q)^(i+1) * moment B i z := by
  have hi (i) : IntegrableOn (fun v => Front.weight v • B i (z,v)) (Ioc (0:ℝ) 1) := by
    have hc : ContinuousOn (fun v => B i (z,v)) (Icc (0:ℝ) 1) := by
      intro v hv
      exact ((hB i (z,v) ⟨hz,hv⟩).continuousAt.comp (f:=fun t => (z,t))
        (by fun_prop)).continuousWithinAt
    obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    have hw : Integrable Front.weight (volume.restrict (Ioc (0:ℝ) 1)) := Front.density.1
    have hm : Measurable Front.weight := by unfold Front.weight;fun_prop
    refine (hw.mul_const M).mono' (hm.aestronglyMeasurable.smul
      ((hc.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    have hp : 0 ≤ Front.weight v := by unfold Front.weight; positivity
    rw [norm_smul,Real.norm_of_nonneg hp]
    exact mul_le_mul_of_nonneg_left (hM _ (Ioc_subset_Icc_self hv)) hp
  simp only [correction,tailSeries,Finset.smul_sum,← mul_smul_comm,moment]
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul]
  exact fun i _ => (hi i).const_mul _

def initial (W : Slab) (z : Rays) : ℂ :=
  ((√(z.2.1*z.2.2))⁻¹ • (leading z.1 : ℂ)) * W.windowWeight (z.2.1+z.2.2)

theorem StrictBand.initial_bound (H : StrictBand T d U) (W : Slab) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U, ‖W.initial z‖ ≤ M := by
  have hc : ContinuousOn W.initial U := by
    intro z hz
    obtain ⟨hl,hr,hs⟩ := H.valid z hz
    have he := hl.smooth.continuousAt.comp (f:=Prod.fst) (continuousAt_fst (p:=z))
    have hs' : ContinuousAt (fun x : Rays => (√(x.2.1*x.2.2))⁻¹) z :=
      ContinuousAt.inv₀ (by fun_prop) (by positivity)
    exact ((hs'.smul (Complex.continuous_ofReal.continuousAt.comp he)).mul
      (W.window_smooth.continuous.continuousAt.comp
        (f:=fun x : Rays => x.2.1+x.2.2) (by fun_prop))).continuousWithinAt
  obtain ⟨M,hM⟩ := H.compact.exists_bound_of_continuousOn hc
  exact ⟨max 0 M,le_max_left ..,fun z hz => (hM z hz).trans (le_max_right ..)⟩

def symbol (A : ℕ → ℂ) (k : ℕ) (q : ℝ) :=
  ∑ i ∈ Finset.range (k+1), (Complex.I / q)^i * A i

theorem StrictBand.polynomial (H : StrictBand T d U) (hw : T-d < W.lo) (k : ℕ) :
    ∃ (A : ℕ → Rays → ℂ) (C : ℝ), 0 ≤ C ∧ A 0 = W.initial ∧
      (∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U, ‖A i z‖ ≤ M) ∧
      ∀ z ∈ U, ∀ h p t : ℝ, |p/h|^(k+1) *
        ‖W.lagged z h p t - phase (p/h*(z.2.1+z.2.2-t)) *
          symbol (fun i => A i z) k (p/h)‖ ≤ C := by
  obtain ⟨B,C,hC,hB,h⟩ := H.series W k
  obtain ⟨D,hD,hd⟩ := H.rapid hw (k+1)
  let A : ℕ → Rays → ℂ := fun i => Nat.casesOn i W.initial (moment B)
  refine ⟨A,D+C,by positivity,rfl,?_,fun z hz u p t => ?_⟩
  · intro i
    cases i with
    | zero => exact H.initial_bound W
    | succ i => exact moment_bound H.compact hB i
  have he : W.corrected B k z u p t = phase (p/u*(z.2.1+z.2.2-t)) *
      symbol (fun i => A i z) k (p/u) := by
    rw [corrected,correction_eq hB hz,symbol,Finset.sum_range_succ']
    simp only [A,pow_zero,one_mul]
    rw [add_comm,mul_add]
    rfl
  rw [←he]
  refine (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _
    (W.delay z u p t) _) (by positivity : 0 ≤ |p/u|^(k+1))).trans ?_
  rw [mul_add]
  exact add_le_add (hd z hz u p t) (h z hz u p t)

end Polygon.Transfer.NormalForm.Cone.Slab
