import Polygon.CapacityBesselLocalGreen

/-! On every open regularity set the actual variational equation
implies the pointwise Helmholtz equation. -/

noncomputable section
namespace Polygon.Strict
open Set MeasureTheory Filter
open scoped Topology

variable {K : Body} {z : Pair} {f : Plane → ℝ} {U : Set Plane} {Λ : ℝ}

lemma scalar_local (he : ∀ᵐ p ∂volume, p ∈ U → z.1 p = f p)
    {g : Plane → ℝ} (hg : Trials.Smooth g) (hs : tsupport g ⊆ U) :
    inner ℝ z.1 (pair hg).1 = ∫ p, f p * g p := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [he,(scalar_mem hg).coeFn_toLp] with p hp hm
  change inner ℝ (z.1 p) ((scalar_mem hg).toLp _ p) = _
  rw [hm,Real.inner_apply,mul_comm]
  by_cases ht : p ∈ tsupport g
  · simp [hp (hs ht),mul_comm]
  · have h₀ : g p = 0 := (notMem_tsupport_iff_eventuallyEq.mp ht).eq_of_nhds
    simp [h₀]

theorem local_helmholtz (hz : z ∈ H0 K)
    (hw : ∀ y ∈ tests K, inner ℝ z.2 y.2 = Λ * inner ℝ z.1 y.1)
    (he : ∀ᵐ p ∂volume, p ∈ interior K.pts → z.1 p = f p)
    {p : Plane} (hp : p ∈ interior K.pts) (hf : ContDiffAt ℝ 2 f p) :
    lap f p = -Λ * f p := by
  let V := interior K.pts ∩ {q | ContDiffAt ℝ 2 f q}
  have ho : IsOpen V := isOpen_interior.inter (isOpen_iff_mem_nhds.mpr fun x hx =>
    (show ContDiffAt ℝ 2 f x from hx).eventually (by simp))
  have hd : ∀ q ∈ V, ContDiffAt ℝ 2 f q := fun _ h => h.2
  let F (q : Plane) := lap f q + Λ * f q
  have hc : ContinuousOn F V := fun q h =>
    ((Local.cont_lap hd q h).add (continuousAt_const.mul (hd q h).continuousAt)).continuousWithinAt
  have hae : ∀ᵐ q ∂volume, q ∈ V → F q = 0 := by
    refine ho.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hc.locallyIntegrableOn ho.measurableSet) ?_
    intro g hcd hcp hs
    have hg : Trials.Smooth g := ⟨hcd,hcp⟩
    have hs' : tsupport g ⊆ interior K.pts := hs.trans inter_subset_left
    have hi := hw (pair hg) ⟨g,hg,hs',rfl⟩
    rw [green hz hg,scalar_local he (lap_smooth hg) (Local.supp_lap hs'),
      scalar_local he hg hs',Local.green hd hg hs] at hi
    have ha := Local.test_mul (Local.cont_lap hd) hg hs
    have hb := Local.test_mul (fun x hx => (hd x hx).continuousAt) hg hs
    calc
      _ = ∫ q, lap f q * g q + Λ * (f q * g q) := by
        apply integral_congr_ae
        filter_upwards with q
        simp only [F,smul_eq_mul]
        ring
      _ = 0 := by
        rw [integral_add ha (hb.const_mul Λ),integral_const_mul]
        linarith
  have hall : EqOn F (fun _ => (0:ℝ)) V :=
    Measure.eqOn_open_of_ae_eq ((ae_restrict_iff' ho.measurableSet).mpr hae) ho hc continuousOn_const
  have h : lap f p + Λ * f p = 0 := hall (show p ∈ V from ⟨hp,hf⟩)
  linarith

end Polygon.Strict
