import Polygon.OrbitSpatialForcingRapid
import Polygon.OrbitSpatialWaveTubeMomentum

/-! # Rapid initial velocity comparison after the time filter -/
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

open FourierTransform

set_option maxHeartbeats 500000 in
theorem planar_velocity_rapid (hr : 0 < r) (hc : Away C) (R : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let s := b*h^angleExponent m
      let w := tube x ξ s (by unfold s; positivity)
      let d := seed hr g hh x ξ
      ‖w.velocity (bandSeed hr hc g hh x ξ) 0 -
        (-Complex.I / (h:ℂ)) • planarFilter (momentum_away hc) h s (w.position d)‖ ≤ M*h^q := by

  obtain ⟨M,hM,hm⟩ := band_tube_velocity hr hc R 1 g m hb q
  obtain ⟨A,hA,ha⟩ := planar_rapid hr (momentum_away hc) R g m hb (q+1)
  refine ⟨M+A,add_nonneg hM hA,?_⟩
  filter_upwards [hm,ha] with h h₁ h₂ hh x ξ hξ s w d
  have hu := h₁ hh x ξ hξ 0 (by norm_num)
  rw [add_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _
    ((-Complex.I/(h:ℂ)) • w.position (bandSeed hr (momentum_away hc) g hh x ξ) 0)
    _).trans (add_le_add hu ?_)
  rw [← smul_sub,norm_smul,norm_div,norm_neg,Complex.norm_I,Complex.norm_real,Real.norm_of_nonneg hh.le]
  refine (mul_le_mul_of_nonneg_left (h₂ hh x ξ hξ) (by positivity : 0 ≤ 1/h)).trans_eq ?_
  rw [Real.rpow_add hh,Real.rpow_one]
  field_simp

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
