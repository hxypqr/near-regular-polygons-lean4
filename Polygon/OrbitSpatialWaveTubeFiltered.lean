import Polygon.OrbitSpatialWaveTubeRadial

/-! # Spatial tails after filtering a propagated packet -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b : ℝ} {C : Cutoff}

lemma filtered_tail (hr : 0 < r) (R : ℝ) (hc : Away C) (g : 𝓢(Plane,ℂ))
    (m k : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R, ∀ η : Plane,
      b*h^angleExponent m ≤ √h*‖η‖ →
      ‖iteratedFDeriv ℝ k (a.filtered hr hc g) η‖ ≤ M*h^q := by
  have hp : 0 < 1/2-angleExponent m := by
    have he := reserve_pos m
    unfold reserve at he
    linarith
  obtain ⟨d,_,hd⟩ := sufficient_order hp 0 q
  rw [add_zero] at hd
  obtain ⟨M,hM,hm⟩ := (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mp
    (filtered_bounded hr R hc g) (d,k)
  refine ⟨M/b^d,by positivity,fun h hh a η he =>
    jet_gain hb hh.1 hh.2 hd (angular_far m hh.1 he) hM.le (norm_nonneg _) ?_⟩
  exact (SchwartzMap.le_seminorm ℂ d k (a.filtered hr hc g) η).trans (hm _ ⟨a,rfl⟩).le

lemma filtered_blown (hr : 0 < r) (R : ℝ) (hc : Away C) (g : 𝓢(Plane,ℂ))
    (m k : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R, ∀ η : Plane,
      b*h^angleExponent m ≤ √h*‖η‖ →
      ‖iteratedFDeriv ℝ k (blown (a.filtered hr hc g) h a.ξ η) 0‖ ≤ M*h^q := by
  choose D hD hd using fun j => filtered_tail hr R hc g m j hb q
  let M := ∑ j ∈ Finset.range (k+1), (k.choose j:ℝ) * |R|^j * D (k-j)
  refine ⟨M,Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (hD _),
    fun h hh a η he => ?_⟩
  refine (blown_bound _ hh.1 hh.2 _ _ k).trans ?_
  unfold M
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [mul_assoc _ (D _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
    (a.band.2.trans (le_abs_self _)) _) (by positivity)) (hd _ h hh a η he)
      (norm_nonneg _) (by positivity)

lemma filtered_state (hr : 0 < r) (R : ℝ) (hc : Away C) (g : 𝓢(Plane,ℂ))
    (m k : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R, ∀ x z : Plane,
      b*h^angleExponent m ≤ dist z x →
      ‖iteratedFDeriv ℝ k (state (a.filtered hr hc g) h x a.ξ) z‖ ≤ M*h^q := by
  obtain ⟨M,hM,hm⟩ := filtered_blown hr R hc g m k hb (1/2+(k:ℝ)+q)
  refine ⟨M,hM,fun h hh a x z he => ?_⟩
  have hs := Real.sqrt_pos.mpr hh.1
  have hu : b*h^angleExponent m ≤ √h*‖(√h)⁻¹ • (z-x)‖ := by
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (√h)⁻¹),
      mul_inv_cancel_left₀ hs.ne',←dist_eq_norm]
    exact he
  refine (mul_le_mul_iff_right₀ (pow_pos hh.1 k)).mp ?_
  rw [state_norm _ hh.1,inv_mul_le_iff₀ hs]
  refine (hm h hh a _ hu).trans ?_
  rw [Real.rpow_add hh.1,Real.rpow_add hh.1,Real.rpow_natCast,←Real.sqrt_eq_rpow]
  exact le_of_eq (by ring)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

