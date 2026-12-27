import Polygon.OrbitHexWaveSommerfeldSpatialScalar

/-! The spatial formula tested in the weak sense determines an a.e.
operator representative. Applied before cutting to a particular body,
it holds for any chart admitting the weak kernel representation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate Window

variable {W : Slab} {C : Cutoff} {h t δ r : ℝ} {T : Plane → Plane}
  {m : FilterMask} {c : Plane} {A : Operators Ambient}

lemma spatial_identify {f : Plane → ℂ} {v : Ambient} (hf : LocallyIntegrable f volume)
    (he : ∀ g : Ambient, Integrable g volume → observer g v = ∫ x, g x * f x) :
    ⇑v =ᵐ[volume] f := by
  have hv := (Lp.memLp v).locallyIntegrable (by norm_num)
  have hz : ∀ᵐ x ∂volume, (⇑v - f) x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero (hv.sub hf)
    intro ψ hψ hq
    let g := fun x : Plane => ψ x • (1:ℂ)
    have hc : Continuous g := hψ.continuous.smul continuous_const
    have hs : HasCompactSupport g := hq.smul_right
    have hg : MemLp g 2 volume := hc.memLp_of_hasCompactSupport hs
    let w := hg.toLp g
    have hw : Integrable w volume :=
      (hc.integrable_of_hasCompactSupport hs).congr hg.coeFn_toLp.symm
    have hpair := he w hw
    rw [observer_apply] at hpair
    simp only [Pi.sub_apply,smul_sub]
    rw [integral_sub (hv.integrable_smul_left_of_hasCompactSupport hψ.continuous hq)
      (hf.integrable_smul_left_of_hasCompactSupport hψ.continuous hq),sub_eq_zero]
    refine Eq.trans (integral_congr_ae ?_) (hpair.trans (integral_congr_ae ?_))
    all_goals
      filter_upwards [hg.coeFn_toLp] with x hx
      change w x = g x at hx
      rw [hx]
      simp only [g,Complex.real_smul,mul_one]
  filter_upwards [hz] with x hx using sub_eq_zero.mp hx

lemma acts_waveKernel (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    (hm : m.InBall c r) (ha : Represents (slabScalar W C h t δ T m) A)
    (v : Ambient) :
    ∀ᵐ x ∂volume, A v x = ∫ y, waveKernel W C h t δ T x y * (m.multiplier v) y := by
  let F (x : Plane) := ∫ y, waveKernel W C h t δ T x y * (m.multiplier v) y
  have hf : Measurable F :=
    ((waveKernel_meas W C h t hd hT).mul
      ((Lp.stronglyMeasurable (m.multiplier v)).measurable.comp measurable_snd)).stronglyMeasurable.integral_prod_right'.measurable
  obtain ⟨M,hM⟩ := waveKernel_bound W C h t hd hT
  have hl : LocallyIntegrable F volume := by
    refine (locallyIntegrable_const (∫ y, M * ‖(m.multiplier v) y‖)).mono
      hf.aestronglyMeasurable (Eventually.of_forall (fun x => ?_))
    refine le_trans (norm_integral_le_of_norm_le ((hm.integrable v).norm.const_mul M) ?_)
      (Real.le_norm_self _)
    filter_upwards with y
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hM x y) (norm_nonneg _)
  exact spatial_identify hl (fun g hg => (ha v g hg).trans (slabScalar_kernel W C h t hd hT hm v g hg))

end Polygon.Hexagon.Packet.Spectral.Region
