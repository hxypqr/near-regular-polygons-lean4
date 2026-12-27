import Polygon.OrbitRouteTailSeries

/-! # Arbitrary-order strict angle expansion for moving time cutoffs

The phase is the physical tip delay. At each order the coefficient
before angular averaging is smooth in the radii, angle and auxiliary
variable, with a uniform error all the way to the two ends of the slab. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set Hexagon.Packet
open scoped ContDiff
open Hexagon.Packet.Front (response tail)
variable {T d : ℝ} {U : Set Rays} {W : Slab}

def correction (B : ℕ → Rays × ℝ → ℂ) (k : ℕ) (z : Rays) (q : ℝ) :=
  ∫ v in Ioc (0:ℝ) 1, Front.weight v • tailSeries B k (z,v) q

lemma angular_bound {B : ℕ → Rays × ℝ → ℂ} {z : Rays} {q : ℝ} {k : ℕ}
    (hB : ∀ i v, v ∈ Icc (0:ℝ) 1 → ContDiffAt ℝ ∞ (B i) (z,v)) :
    IntegrableOn (fun v => Front.weight v • tailSeries B k (z,v) q) (Ioc (0:ℝ) 1) := by
  have hc : ContinuousOn (fun v => tailSeries B k (z,v) q) (Icc (0:ℝ) 1) := by
    refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
    intro v hv
    exact ((hB i v hv).continuousAt.comp (f:=fun t => (z,t))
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

lemma translated_series {d : ℝ} (hd : 0 < d) {χ : ℝ → ℂ} (hχ : ContDiff ℝ ∞ χ)
    {F : ℝ → ℝ → ℂ} (hc : ContinuousOn (Function.uncurry F) (Icc 0 1 ×ˢ Icc 0 d))
    {B : ℕ → Rays × ℝ → ℂ} {z : Rays} {q M : ℝ} {k : ℕ} {c : ℂ}
    (hB : ∀ i v, v ∈ Icc (0:ℝ) 1 → ContDiffAt ℝ ∞ (B i) (z,v))
    (he : ∀ v ∈ Icc (0:ℝ) 1, ‖response (F v) d χ q - c - tailSeries B k (z,v) q‖ ≤ M) :
    ‖response (blend F) d χ q - π • c - correction B k z q‖ ≤ π*M := by
  obtain ⟨hi,hh⟩ := translated_blend hd hχ hc q
  have hw : Integrable Front.weight (volume.restrict (Ioc (0:ℝ) 1)) := Front.density.1
  have hi' : IntegrableOn (fun v => Front.weight v • response (F v) d χ q -
      Front.weight v • c) (Ioc (0:ℝ) 1) := hi.sub (hw.smul_const c)
  rw [hh,←Front.density.2,←integral_smul_const,←integral_sub hi (hw.smul_const c),
    correction,←integral_sub hi' (angular_bound (k:=k) (q:=q) hB),←integral_mul_const]
  apply norm_integral_le_of_norm_le (hw.mul_const M)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
  have hp : 0 ≤ Front.weight v := by unfold Front.weight; positivity
  rw [←smul_sub,←smul_sub,norm_smul,Real.norm_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left (he _ (Ioc_subset_Icc_self hv)) hp

def corrected (W : Slab) (B : ℕ → Rays × ℝ → ℂ) (k : ℕ) (z : Rays) (h p t : ℝ) :=
  W.prompt z h p t + phase (p/h*(z.2.1+z.2.2-t)) * correction B k z (p/h)

theorem StrictBand.series (H : StrictBand T d U) (W : Slab) (k : ℕ) :
    ∃ (B : ℕ → Rays × ℝ → ℂ) (C : ℝ), 0 ≤ C ∧
      (∀ i z, z ∈ U ×ˢ Icc (0:ℝ) 1 → ContDiffAt ℝ ∞ (B i) z) ∧
      ∀ z ∈ U, ∀ h p t : ℝ,
        |p/h|^(k+1) * ‖W.delay z h p t - W.corrected B k z h p t‖ ≤ C := by
  obtain ⟨A,hA,h₀,hD⟩ := H.profiles W
  let f := fun (w : Rays × ℝ) => deriv (A w) * W.translate (w.1.2.1+w.1.2.2)
  have hw := W.pos.trans_le W.ordered
  have hf : ∀ x ∈ (U ×ˢ Icc (0:ℝ) 1) ×ˢ Icc 0 W.hi,
      ContDiffAt ℝ ∞ (Function.uncurry f) x := by
    intro x hx
    have hh := W.window_smooth
    have ht : ContDiff ℝ ∞
        (fun y : (Rays × ℝ) × ℝ => W.windowWeight (y.1.1.2.1+y.1.1.2.2+y.2)) := by fun_prop
    exact (partial_smooth (hA x hx)).mul ht.contDiffAt
  have he (w) (hw : w ∈ U ×ˢ Icc (0:ℝ) 1) : f w =ᶠ[𝓝 W.hi] fun _ => 0 := by
    obtain ⟨_,hr,hs⟩ := H.valid _ hw.1
    filter_upwards [eventually_gt_nhds (show W.hi-(w.1.2.1+w.1.2.2) < W.hi by linarith)]
      with t ht
    have ht' : w.1.2.1+w.1.2.2+t ∉ Ioo W.lo W.hi := fun h => by linarith [h.2]
    simp only [f,Pi.mul_apply,translate,(W.window_outside ht').eq_of_nhds,mul_zero]
  obtain ⟨B,C,hC,hB,h⟩ := tail_series hw (H.compact.prod isCompact_Icc) hf he k
  refine ⟨B,π*C,by positivity,hB,fun z hz u p t => ?_⟩
  obtain ⟨hl,hr,hs⟩ := H.valid z hz
  rw [hD _ hz,corrected,prompt_eq hl,←mul_add,←mul_sub,norm_mul,norm_phase,
    one_mul,←sub_sub]
  by_cases hq : p/u = 0
  · rw [hq,abs_zero,zero_pow (by omega),zero_mul]
    positivity
  have hq' := pow_pos (abs_pos.mpr hq) (k+1)
  have hc : ContinuousOn (Function.uncurry (fun v => A (z,v))) (Icc 0 1 ×ˢ Icc 0 W.hi) := by
    intro w hw'
    exact ((hA ((z,w.1),w.2) ⟨⟨hz,hw'.1⟩,hw'.2⟩).continuousAt.comp
      (f:=fun y : ℝ × ℝ => ((z,y.1),y.2)) (by fun_prop)).continuousWithinAt
  rw [mul_comm,←le_div_iff₀ hq',mul_div_assoc]
  apply translated_series hw (W.translate_smooth _) hc (fun i v hv => hB i _ ⟨hz,hv⟩)
  intro v hv
  have ha (t : ℝ) (ht : t ∈ Icc 0 W.hi) : ContDiffAt ℝ ∞ (A (z,v)) t :=
    (hA ((z,v),t) ⟨⟨hz,hv⟩,ht⟩).comp t (contDiffAt_const.prodMk contDiffAt_id)
  rw [translated_response hw ha (W.translate_smooth _) (W.translate_end (by positivity)),
    h₀ z hz,add_sub_cancel_left,le_div_iff₀ hq',mul_comm]
  exact h (z,v) ⟨hz,hv⟩ (p/u)

end Polygon.Transfer.NormalForm.Cone.Slab
