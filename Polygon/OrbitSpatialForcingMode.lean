import Polygon.OrbitSpatialWaveTubeBand

/-! # Exact time-filter inversion for the compact spectral seed -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail
open scoped InnerProductSpace SchwartzMap
variable {C : Cutoff} {h : ℝ}

lemma mode_inversion (hc : Away C) (hh : 0 < h) (y ζ : Plane) (b : ℂ) :
    (∫ τ, signal hc τ * (Hexagon.Packet.phase (Data.angular (2*π*h*τ) y ζ) * b +
      Hexagon.Packet.phase (Data.angular (-(2*π*h*τ)) y ζ) * b)) =
    Hexagon.Packet.phase (Data.angular 0 y ζ) * ((C.chi 3 (h*(2*π*‖ζ‖)):ℂ) * b) := by
  have he := scalar_cosine hc 0 hh (by positivity : 0 ≤ 2*π*‖ζ‖)
  simp only [zero_add,neg_zero,zero_mul,show Hexagon.Packet.phase 0 = 1 by
    simp [Hexagon.Packet.phase],mul_one] at he
  rw [← he,mul_left_comm,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with τ
  rw [Data.angular,Data.angular,Data.angular,mul_zero,zero_mul,zero_add,phase_add,phase_add,
    show -2*π*(2*π*h*τ)*‖ζ‖ = -(2*π*h*τ)*(2*π*‖ζ‖) by ring,
    show -2*π*(-(2*π*h*τ))*‖ζ‖ = (2*π*h*τ)*(2*π*‖ζ‖) by ring]
  ring

lemma momentum_field (hr : 0 < r) (hc : Away C) (g : 𝓢(Plane,ℂ)) (hh : 0 < h)
    (x ξ y : Plane) (s : ℝ) :
    (bandSeed hr hc g hh x ξ).dt.field s y = (-Complex.I/(h:ℂ)) *
      (bandSeed hr (momentum_away hc) g hh x ξ).field s y := by
  rw [Data.field,Data.field,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ζ
  have hh' : (h:ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  simp only [Data.dt,Data.jet,bandSeed_F,momentum_chi,Complex.ofReal_mul,Complex.ofReal_neg]
  field_simp

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
