import Polygon.OrbitWordParamConePairGate

/-! # Joint measurability of the physical Fourier windows and the model pulse -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


open Hexagon.Packet.Front

variable {Ω : Type} [MeasurableSpace Ω] {q t : Ω → ℝ}

lemma timed_derivative {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ) (q t T : ℝ) :
    deriv (fun x => χ x * phase (q*(x-T))) t =
      deriv χ t * phase (q*(t-T)) + χ t * (q*Complex.I * phase (q*(t-T))) := by
  have hw : HasDerivAt (fun x => phase (q*(x-T))) (q*Complex.I*phase (q*(t-T))) t := by
    have he := ((((hasDerivAt_id' t).sub_const T).const_mul q).ofReal_comp.mul_const Complex.I).cexp
    convert he using 1 <;> first | rfl | (simp [phase]; ring)
  exact (((hc.differentiable (by simp) t).hasDerivAt).mul hw).deriv

lemma derivative_meas {χ : ℝ → ℂ} (hc : ContDiff ℝ ∞ χ)
    (hq : Measurable q) (ht : Measurable t) (T : ℝ) :
    Measurable (fun z => deriv (fun x => χ x * phase (q z*(x-T))) (t z)) := by
  simp_rw [timed_derivative hc]
  have hm := (hc.continuous_deriv (by simp)).measurable
  have hn := hc.continuous.measurable
  unfold phase
  fun_prop

lemma Slab.physical_meas (W : Slab) {δ : ℝ} (hd : δ ∈ Ioo 0 π)
    {x y : Ω → Plane} (hx : Measurable x) (hy : Measurable y) (hq : Measurable q)
    (h T : ℝ) :
    Measurable (fun z => (W.test h (q z) T).weakKernel δ (x z) (y z)) := by
  let G := fun z t => (W.test h (q z) T).weight t * (Sector.retardedPair δ (x z) (y z) t : ℂ)
  have hw : Measurable (fun w : Ω × ℝ => (W.test h (q w.1) T).weight w.2) :=
    (derivative_meas W.smooth ((hq.comp measurable_fst).div_const h) measurable_snd T).neg
  have hm : Measurable (Function.uncurry G) :=
    hw.mul (Complex.continuous_ofReal.measurable.comp (Sector.retarded_pair_meas hd
      (hx.comp measurable_fst) (hy.comp measurable_fst) measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc W.lo W.hi))).measurable

lemma Gate.moving_meas (g : Gate) {u : Ω → Angle} {r s : Ω → ℝ}
    (hu : Measurable u) (hr : Measurable r) (hs : Measurable s) (hq : Measurable q)
    (h : ℝ) :
    Measurable (fun z => g.moving (u z) (r z) (s z) h (q z)) := by
  let G := fun z t => blend (fun v => sample (u z,(r z,s z),v)) t *
    deriv (fun x => g.χ x * phase (q z/h*x)) t
  have hf : Measurable (fun w : Ω × ℝ =>
      blend (fun v => sample (u w.1,(r w.1,s w.1),v)) w.2) := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc (0:ℝ) 1))
      (f:=fun w : (Ω × ℝ) × ℝ => Front.weight w.2 •
        sample (u w.1.1,(r w.1.1,s w.1.1),w.2) w.1.2)
    apply Measurable.stronglyMeasurable
    simp only [sample,kernel,A,B,κ,Front.angularFactor,
      Front.offset,Front.weight,Real.arcosh]
    fun_prop
  have hd := derivative_meas g.smooth ((hq.comp measurable_fst).div_const h)
    (measurable_snd (α:=Ω)) 0
  simp only [sub_zero] at hd
  have hm : Measurable (Function.uncurry G) := hf.mul hd
  simp only [Gate.moving,response,intervalIntegral.integral_of_le g.pos.le]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc 0 g.d))).measurable.neg

lemma profile_meas (g : Gate) {δ : ℝ} {x y : Ω → Plane} (hx : Measurable x)
    (hy : Measurable y) (hq : Measurable q) (e : Bool) (h T : ℝ) :
    Measurable (fun z => profile g (physicalRays δ (x z) (y z) e) h (q z) T) := by
  have hu : Measurable (fun z => (physicalRays δ (x z) (y z) e).1) := by
    have hx' := Sector.azimuth_meas.comp hx
    have hy' := Sector.azimuth_meas.comp hy
    cases e
    · exact measurable_const.prodMk (hx'.sub hy')
    exact measurable_const.prodMk (hx'.add hy')
  simp only [profile,physicalRays]
  have hm : Measurable (fun z => (√(‖x z‖ * ‖y z‖))⁻¹) := by fun_prop
  have hp : Measurable (fun z => phase (q z/h*(‖x z‖+‖y z‖-T))) := by unfold phase;fun_prop
  exact hp.mul (hm.smul (g.moving_meas hu hx.norm hy.norm hq h))


end Polygon.Transfer.NormalForm.Cone
