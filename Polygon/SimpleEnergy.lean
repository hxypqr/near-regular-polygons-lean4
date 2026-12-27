import Polygon.SimpleEnergyPoint
import Polygon.StrictRayleigh

/-! A local logarithmic energy bound for arbitrary normalized trials
whose energy exceeds the first variational value by at most a². -/
noncomputable section
namespace Polygon.Strict
open MeasureTheory Set

namespace SimpleEnergy
variable {u η : Plane → ℝ} {a : ℝ} {K : Body} {S : Set Plane}

lemma mass_lower (hu : Trials.Smooth u) (hη : Trials.Smooth η)
    (hi : tsupport u ⊆ interior K.pts) (ha : 0 < a) (ha' : a ≤ 1) :
    Trials.mass u ≤ Trials.mass (trial u η a) + a^2*(Trials.mass u + volume.real K.pts) := by
  let f := K.pts.indicator (fun _ => (1:ℝ))
  have hf : Integrable f volume :=
    (integrableOn_const K.compact.measure_lt_top.ne).integrable_indicator K.compact.measurableSet
  have hf' : (∫ x, f x) = volume.real K.pts := by
    unfold f
    rw [integral_indicator K.compact.measurableSet,setIntegral_const,smul_eq_mul,mul_one]
  have ht := (smooth hu hη ha).mass_int
  have hui : Integrable (fun x => (u x)^2 + f x) volume := hu.mass_int.add hf
  have hm : (∫ x, (u x)^2) ≤
      ∫ x, (trial u η a x)^2 + a^2*((u x)^2 + f x) := by
    apply integral_mono hu.mass_int (ht.add (hui.const_mul (a^2)))
    intro x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ K.pts
    · rw [show f x = 1 from indicator_of_mem hx _]
      exact mass_point u η ha ha' x
    have hux := (Trials.away (u := u) (fun h => hx (interior_subset (hi h)))).1
    rw [hux,show f x = 0 from indicator_of_notMem hx _]
    simp only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero]
    exact sq_nonneg _
  rw [integral_add ht (hui.const_mul (a^2)),integral_const_mul,
    integral_add hu.mass_int hf,hf'] at hm
  exact hm

lemma energy_upper (hu : Trials.Smooth u) (hη : Trials.Smooth η)
    (hs : IsCompact S) (he : ∀ x ∈ S, η x = 1 ∧ fderiv ℝ η x = 0) (ha : 0 < a) :
    Trials.energy (trial u η a) + a^2 *
      (∫ x in S, ‖fderiv ℝ u x‖^2 / ((u x)^2 + a^2)) ≤
        Trials.energy u + a^2 * Trials.energy η := by
  let f := fun x => ‖fderiv ℝ u x‖^2 / ((u x)^2 + a^2)
  have hc : Continuous f :=
    ((hu.cd.continuous_fderiv (by simp)).norm.pow 2).div
      ((hu.cd.continuous.pow 2).add continuous_const) (fun x => by positivity)
  have hf : Integrable (S.indicator f) volume :=
    (hc.continuousOn.integrableOn_compact hs).integrable_indicator hs.measurableSet
  have ht := (smooth hu hη ha).energy_int
  have h : (∫ x, ‖fderiv ℝ (trial u η a) x‖^2 + a^2 * S.indicator f x) ≤
      ∫ x, ‖fderiv ℝ u x‖^2 + a^2 * ‖fderiv ℝ η x‖^2 := by
    apply integral_mono (ht.add (hf.const_mul _)) (hu.energy_int.add (hη.energy_int.const_mul _))
    intro x
    simp only [Pi.add_apply]
    by_cases hx : x ∈ S
    · rw [indicator_of_mem hx]
      exact grad_plateau hu hη ha x (he x hx).1 (he x hx).2
    rw [indicator_of_notMem hx,mul_zero,add_zero]
    exact grad_upper hu hη ha x
  rw [integral_add ht (hf.const_mul _),integral_const_mul,integral_indicator hs.measurableSet,
    integral_add hu.energy_int (hη.energy_int.const_mul _),integral_const_mul] at h
  exact h

end SimpleEnergy

open SimpleEnergy in
theorem local_log_bound (K : Body) : LocalLogBound K := by
  intro S hs hi
  obtain ⟨η,hη,hinside,hcut⟩ := cutoff hs hi
  refine ⟨1 + Trials.energy η + eigen K 0 * (1 + volume.real K.pts),?_⟩
  intro u a hu hus hm ha ha' hsmall
  have hm' := mass_lower hu hη hus ha ha'
  rw [hm] at hm'
  have hl := test_lower (smooth hu hη ha)
    (support.trans (union_subset hus hinside))
  have h₁ := mul_le_mul_of_nonneg_left hm' (eigen_nonneg K 0)
  have h₂ := energy_upper hu hη hs hcut ha
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos ha)
  linarith only [hsmall,hl,h₁,h₂]

end Polygon.Strict
