import Polygon.OrbitSpatialForcingInversion
import Polygon.OrbitSpatialForcingQuadrature

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
open scoped SchwartzMap
variable {C : Cutoff} {h b α : ℝ}

def signalTail (hc : Away C) (h r : ℝ) := ∫ τ in (near h r)ᶜ, ‖signal hc τ‖

lemma scalar_gap (hc : Away C) (h r : ℝ) (F G : ℝ → ℂ)
    (hF : Integrable (fun τ => signal hc τ * F τ))
    (hG : IntegrableOn (fun τ => signal hc τ * G τ) (near h r))
    (hr : 0 ≤ r) (ha : 0 ≤ α) (hb : 0 ≤ b)
    (he : ∀ τ, ‖F τ‖ ≤ b) (hg : ∀ τ, ‖G τ‖ ≤ b)
    (hs : ∀ τ ∈ near h (r/8), ‖F τ-G τ‖ ≤ α) :
    ‖(∫ τ, signal hc τ * F τ) - ∫ τ in near h r, signal hc τ * G τ‖ ≤
      signalMass hc * α + signalTail hc h (r/8) * (b+b) := by
  let S := (near h (r/8))ᶜ
  have hi : Integrable (fun τ => ‖signal hc τ‖) := (signal hc).integrable.norm
  have hm : Integrable (S.indicator (fun τ => ‖signal hc τ‖ * (b+b))) :=
    ((hi.mul_const _).indicator (near_measurable _ _).compl)
  rw [← integral_indicator (near_measurable h r),← integral_sub hF
    ((integrable_indicator_iff (near_measurable h r)).mpr hG)]
  refine (norm_integral_le_of_norm_le ((hi.mul_const α).add hm) ?_).trans_eq ?_
  · filter_upwards with τ
    by_cases hh : τ ∈ near h (r/8)
    · have ht : τ ∈ near h r := (show |2*π*h*τ| < r/8 from hh).trans_le (by linarith)
      rw [Pi.add_apply,indicator_of_mem ht,indicator_of_notMem (show τ ∉ S from not_not.mpr hh),
        add_zero,← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left (hs τ hh) (norm_nonneg _)
    rw [Pi.add_apply,indicator_of_mem (show τ ∈ S from hh)]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    by_cases ht : τ ∈ near h r
    · rw [indicator_of_mem ht,← mul_sub,norm_mul]
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add (he τ) (hg τ))) (norm_nonneg _)
    rw [indicator_of_notMem ht,sub_zero,norm_mul]
    exact mul_le_mul_of_nonneg_left ((he τ).trans (le_add_of_nonneg_right hb)) (norm_nonneg _)
  simp only [Pi.add_apply]
  rw [integral_add (hi.mul_const α) hm,integral_mul_const,
    integral_indicator (near_measurable h (r/8)).compl,integral_mul_const]
  rfl

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
