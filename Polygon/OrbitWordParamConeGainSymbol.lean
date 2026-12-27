import Polygon.OrbitWordParamConeGainProfiles

/-! # Termwise Fourier transform of the outgoing symbol with explicit remainder -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

def profileSum (C : Cutoff) (A : ℕ → ℂ) (k : ℕ) (h v : ℝ) : ℂ :=
  ∑ i ∈ Finset.range (k+1), inverseProfile C i v * (↑h^i * A i)

lemma transformed_symbol (hc : Away C) (A : ℕ → ℂ) (k : ℕ) (h u : ℝ) :
    let f := fun p => (C.chi 3 p : ℂ) * (phase (p/h*u) * symbol A k (p/h))
    Integrable f ∧ (∫ p, f p) = profileSum C A k h (u/h) := by
  intro f
  let G := fun (i : ℕ) (p : ℝ) => inverseBand C i p * phase (u/h*p) * ((h:ℂ)^i * A i)
  have he : f = fun p => ∑ i ∈ Finset.range (k+1), G i p := by
    funext p
    simp only [f,symbol,Finset.mul_sum,G,inverseBand,Complex.ofReal_div,div_div_eq_mul_div,
      show (p/h*u) = u/h*p by ring]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [show Complex.I * (h:ℂ) / p = Complex.I / p * h by ring,mul_pow]
    ring
  have hi (i) (_ : i ∈ Finset.range (k+1)) : Integrable (G i) :=
    (inverse_integrable hc i (u/h)).mul_const _
  rw [he,integral_finsetSum _ hi]
  refine ⟨integrable_finsetSum _ hi,?_⟩
  unfold profileSum
  refine Finset.sum_congr rfl fun i _ => ?_
  exact integral_mul_const _ _

lemma lagged_meas (W : Slab) {z : Rays} (hz : 0 < z.1.1) (h t : ℝ) :
    Measurable (fun p => W.lagged z h p t) := by
  let G := fun p u => (W.test h p t).weight u *
    (Sector.retarded z.1.1 z.1.2 z.2.1 z.2.2 u:ℂ)
  have hw : Measurable (fun q : ℝ × ℝ => (W.test h q.1 t).weight q.2) :=
    (derivative_meas W.smooth (measurable_fst.div_const h) measurable_snd t).neg
  have hm : Measurable (Function.uncurry G) :=
    hw.mul (Complex.continuous_ofReal.measurable.comp
      (Sector.retarded_meas hz measurable_const measurable_const measurable_const measurable_snd))
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume.restrict (Ioc W.lo W.hi))).measurable

lemma symbol_err {M a : ℝ} (ha : 0 < a)
    (hC : ∀ p, C.band.weight p ≠ 0 → a ≤ p)
    {F G : ℝ → ℂ} {k : ℕ} (he : ∀ p : ℝ, |p/h|^k * ‖F p - G p‖ ≤ M)
    (hh : 0 < h) (p : ℝ) :
    ‖(C.chi 3 p:ℂ) * F p - (C.chi 3 p:ℂ) * G p‖ ≤
      |C.chi 3 p| * (M/a^k*h^k) := by
  by_cases hz : C.band.weight p = 0
  · simp [Cutoff.chi,hz]
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hp := hC p hz
  have hb := he p
  rw [abs_of_pos (div_pos (ha.trans_le hp) hh),div_pow] at hb
  have hh' := (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ ha.le hp k)
      (pow_nonneg hh.le k)) (norm_nonneg _)).trans hb
  field_simp at hh' ⊢
  exact hh'

end Polygon.Transfer.NormalForm.Cone.Slab
