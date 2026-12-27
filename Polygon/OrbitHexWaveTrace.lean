import Polygon.OrbitHexPhysical
import Polygon.SpectralGrowth

/-! A single complex, unnormalised half-wave trace supplies all degree
projections.  The ordered spectrum occurs only in a finite sum for h > 0. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Finset MeasureTheory OrbitMark Transfer Physical

def phase (a : ℝ) : ℂ := Complex.exp (a * Complex.I)

lemma phase_add (a b : ℝ) : phase (a+b) = phase a * phase b := by
  simp [phase,add_mul,Complex.exp_add]

lemma norm_phase (a : ℝ) : ‖phase a‖ = 1 := Complex.norm_exp_ofReal_mul_I _

def observe (a : ℝ) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.lsmul ℝ ℂ (E:=ℂ) (phase a))

lemma observe_phase (a b : ℝ) : observe a (phase b) = cos (b+a) := by
  change (phase a * phase b).re = _
  rw [← phase_add,add_comm]
  exact Complex.exp_ofReal_mul_I_re _

def projected (L : ℝ) (d : ℕ) : ℂ →L[ℝ] ℝ :=
  Transfer.normalize 3 L • observe (correction 3 - (d:ℝ)*(π/2))

def kernel (C : Cutoff) (L h y : ℝ) := C.chi 3 (h * √y) • phase (-L * √y)

variable {R : Body} (hn : 3 ≤ 6) (hR : Regular 6 R) (C : Cutoff) (L : ℝ)

def raw (h : ℝ) (x : space 6) :=
  ∑' j, kernel C L h (roots hn hR j (h • x))

lemma summable {h : ℝ} (hh : 0 < h) (x : space 6) :
    Summable fun j => kernel C L h (roots hn hR j (h • x)) := by
  obtain ⟨b,hb⟩ := C.band.compact.isCompact.bddAbove
  have ht := (tendsto_sqrt_atTop.comp (eigen_diverges
    (OrbitFactor.body hn hR (h • x)))).const_mul_atTop hh
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (eventually_gt_atTop b))
  apply summable_of_ne_finset_zero (s := range N)
  intro j hj
  have hw : C.band.weight (h * √(roots hn hR j (h • x))) = 0 := by
    by_contra hn'
    exact (hN j (le_of_not_gt (mt mem_range.mpr hj))).not_ge (hb (subset_tsupport _ hn'))
  rw [kernel,Cutoff.chi,hw,zero_mul,zero_smul]

lemma to_trace (d : ℕ) {h : ℝ} (hh : 0 < h) (x : space 6) :
    C.trace hn hR 3 d L (Transfer.normalize 3 L) (correction 3) h x =
      h ^ (-(1:ℝ)/2) * projected L d (raw hn hR C L h x) := by
  unfold raw Cutoff.trace
  rw [ContinuousLinearMap.map_tsum _ (summable hn hR C L hh x),← tsum_mul_left]
  refine tsum_congr fun j => ?_
  rw [kernel,projected,map_smul,_root_.smul_apply,observe_phase,
    smul_eq_mul,smul_eq_mul,Cutoff.multiplier]
  rw [show 1 - (↑(3:ℕ):ℝ)/2 = -(1:ℝ)/2 by norm_num,← add_sub_assoc]
  ring

def profile (C : Cutoff) (v : ℝ) : ℂ := ∫ ρ, C.band.weight ρ • phase (ρ*v)

lemma profile_integrable (v : ℝ) :
    Integrable (fun ρ => C.band.weight ρ • phase (ρ*v)) := by
  have hv : Continuous (fun ρ => C.band.weight ρ • phase (ρ*v)) :=
    C.band.continuous.smul (by unfold phase; fun_prop)
  apply hv.integrable_of_hasCompactSupport
  exact C.band.compact.smul_right

lemma observe_profile (d : ℕ) (v : ℝ) :
    observe (-(d:ℝ)*(π/2)) (profile C v) = C.band.profile d 0 v := by
  rw [profile,← ContinuousLinearMap.integral_comp_comm _ (profile_integrable C v),
    Wave.Band.profile]
  apply integral_congr_ae
  filter_upwards with ρ
  rw [map_smul,observe_phase,smul_eq_mul,Wave.Band.kernel]
  simp [sub_eq_add_neg]

def prefactor (L : ℝ) : ℂ :=
  ((2*π)^((3:ℝ)/2-1) * L) • phase ((3:ℝ)*π/4)

lemma projected_main {L : ℝ} (hL : 0 < L) (d : ℕ) (z : ℂ) :
    projected L d (prefactor L * z) = observe (-(d:ℝ)*(π/2)) z := by
  let a := (2*π)^((3:ℝ)/2-1) * L
  have ha : a ≠ 0 := by unfold a; positivity
  rw [projected,_root_.smul_apply,prefactor,smul_mul_assoc,map_smul,
    smul_eq_mul,smul_eq_mul]
  change a⁻¹ * (a * _) = _
  rw [inv_mul_cancel_left₀ ha]
  change (phase (correction 3 - (d:ℝ)*(π/2)) * (phase ((3:ℝ)*π/4) * z)).re = _
  rw [← mul_assoc,← phase_add,show correction 3 - (d:ℝ)*(π/2) + 3*π/4 =
    -(d:ℝ)*(π/2) by unfold correction; push_cast; ring]
  rfl

end Polygon.Hexagon.Packet
