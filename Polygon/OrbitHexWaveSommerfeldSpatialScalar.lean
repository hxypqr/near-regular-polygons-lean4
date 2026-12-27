import Polygon.OrbitHexWaveSommerfeldSpatialDensity

/-! Absolute Fubini over the frequency band recovers a scalar pairing
with the spatial kernel. No continuity is required of the input vector. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Region
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate

variable (W : Slab) (C : Cutoff) (h t : ℝ) {δ r : ℝ} {T : Plane → Plane}
  {m : FilterMask} {c : Plane}

theorem slabScalar_kernel (hd : δ ∈ Ioo 0 π) (hT : Measurable T)
    (hm : m.InBall c r) (v g : Ambient) (hg : Integrable g volume) :
    slabScalar W C h t δ T m v g =
      ∫ x, g x * ∫ y, waveKernel W C h t δ T x y * (m.multiplier v) y := by
  let f := m.multiplier v
  let F := waveDensity W C h t δ T
  let G := fun x p => ∫ y, f y * F x y p
  obtain ⟨M,hM⟩ := waveDensity_data W C h t hd hT
  have hf := (Lp.stronglyMeasurable f).measurable
  have row (x) := Sector.exchange hf (hm.integrable v)
    (show Measurable (Function.uncurry (F x)) from
      waveDensity_meas W C h t hd hT measurable_const measurable_fst measurable_snd)
    (ae_of_all _ (fun y => (hM x y).1)) (fun y => (hM x y).2)
  have hG : Measurable (Function.uncurry G) := by
    have he : Measurable (fun z : (Plane × ℝ) × Plane =>
        f z.2 * F z.1.1 z.2 z.1.2) :=
      (hf.comp measurable_snd).mul (waveDensity_meas W C h t hd hT
        (measurable_fst.comp measurable_fst) measurable_snd (measurable_snd.comp measurable_fst))
    exact he.stronglyMeasurable.integral_prod_right'.measurable
  have hpair := Sector.exchange (Lp.stronglyMeasurable g).measurable hg hG
    (ae_of_all _ (fun x => (row x).1)) (fun x => (row x).2.1)
  have he : (∫ p, weakBand W C h t δ T m v g p) = ∫ x, g x * ∫ p, G x p := by
    refine Eq.trans (integral_congr_ae ?_) hpair.2.2
    filter_upwards with p
    unfold weakBand Sector.Test.pair G
    simp only [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    apply integral_congr_ae
    filter_upwards with y
    unfold F f waveDensity
    ring
  rw [slabScalar,he,← integral_smul]
  apply integral_congr_ae
  filter_upwards with x
  unfold G
  rw [(row x).2.2,Complex.real_smul]
  simp only [← integral_const_mul,waveKernel,Complex.real_smul]
  apply integral_congr_ae
  filter_upwards with y
  unfold F f
  simp only [integral_const_mul]
  ring

end Polygon.Hexagon.Packet.Spectral.Region
