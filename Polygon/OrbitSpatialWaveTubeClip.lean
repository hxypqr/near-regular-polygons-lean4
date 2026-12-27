import Polygon.OrbitSpatialWaveTubeRadial
import Polygon.OrbitSpatialWaveTubeCompare

/-! # Uniform clipping losses for filtered terminal packets -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b : ℝ} {C : Cutoff}

lemma filtered_weighted_tail (hr : 0 < r) (R : ℝ) (hc : Away C) (g : 𝓢(Plane,ℂ))
    (m k l : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R, ∀ η : Plane,
      b*h^angleExponent m ≤ √h*‖η‖ →
      ‖η‖^l * ‖iteratedFDeriv ℝ k (a.filtered hr hc g) η‖ ≤ M*h^q := by
  have hp : 0 < 1/2-angleExponent m := by
    have he := reserve_pos m
    unfold reserve at he
    linarith
  obtain ⟨d,_,hd⟩ := sufficient_order hp 0 q
  rw [add_zero] at hd
  obtain ⟨M,hM,hm⟩ := (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mp
    (filtered_bounded hr R hc g) (d+l,k)
  refine ⟨M/b^d,by positivity,fun h hh a η he =>
    jet_gain hb hh.1 hh.2 hd (angular_far m hh.1 he) hM.le (by positivity) ?_⟩
  rw [←mul_assoc,←pow_add]
  exact (SchwartzMap.le_seminorm ℂ (d+l) k (a.filtered hr hc g) η).trans (hm _ ⟨a,rfl⟩).le

theorem filtered_oriented_tail (hr : 0 < r) (R : ℝ) (hc : Away C) (g : 𝓢(Plane, ℂ))
    (m k : ℕ) {b : ℝ} (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ a : Frame r R,
      ∀ e : Plane ≃ᵢ Plane, ∀ η : Plane, b*h^angleExponent m ≤ √h*‖η‖ →
      ‖iteratedFDeriv ℝ k (rotate e (a.filtered hr hc g)) η‖ ≤ M*h^q*weight η := by
  obtain ⟨C,hC,hu'⟩ := filtered_weighted_tail hr R hc g m k 0 hb q
  obtain ⟨D,hD,hd⟩ := filtered_weighted_tail hr R hc g m k 4 hb q
  refine ⟨16*(C+D),by positivity,fun h hh a e η he => ?_⟩
  have hp : b*h^angleExponent m ≤ √h*‖e.toRealLinearIsometryEquiv η‖ := by
    rwa [LinearIsometryEquiv.norm_map]
  have hu := hu' h hh a _ hp
  rw [pow_zero,one_mul] at hu
  have hv := two_jets (norm_nonneg _) hu (hd h hh a _ hp)
  rw [rotate_jets]
  simpa only [weight,LinearIsometryEquiv.norm_map,add_mul,mul_assoc] using hv

theorem filtered_truncate (hr : 0 < r) (R : ℝ) (hc : Away C) (g : 𝓢(Plane, ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ 1 → ∀ a : Frame r R,
      ∀ e : Plane ≃ᵢ Plane, ∀ y v : Plane, ∀ F : FilterMask,
      (∀ z, dist z y < b*h^angleExponent m → F.f z = 1) →
      let w := packet (rotate e (a.filtered hr hc g)) hh y v
      ‖w - F.clip w‖ ≤ C*h^q := by
  obtain ⟨M,hM,hm⟩ := filtered_oriented_tail hr R hc g m 0 hb q
  have hi : 0 ≤ ∫ z, weight z := integral_nonneg weight_nonneg
  refine ⟨2*M*√(∫ z, weight z),by positivity,fun h hh hu a e y v F hF => ?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  rw [show 2*M*√(∫ z, weight z)*h^q = 2*(M*h^q)*√(∫ z, weight z) by ring,
    mul_pow,Real.sq_sqrt hi]
  apply away_state hh y v F hF
  intro η hη
  simpa only [norm_iteratedFDeriv_zero] using hm h ⟨hh,hu⟩ a e η hη


end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

