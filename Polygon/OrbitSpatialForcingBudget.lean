import Polygon.OrbitSpatialForcingBand
import Polygon.OrbitSpatialForcingVelocity

/-! # Simultaneous absorption of both Cauchy errors and both forcing terms -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open Tail

lemma pass_budget {C : Cutoff} (hc : Away C) {q h M A B E F x y z : ℝ}
    (hh : h ∈ Ioc (0:ℝ) 1) (hs : s ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ T)
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (he : x ≤ E*h^q) (hf : y ≤ F*h^q) (hz : z ≤ M*h^q) :
    T*(2*(B*h^(q+1)))*T +
        (2*x + signalMass hc * (4*s^2*(A*h^(q+1)))) +
        T*(2*y + (1/h)*(signalMass (momentum_away hc) * (4*s^2*(A*h^(q+1))))) + z ≤
      (T*(2*B)*T + (2*E + signalMass hc * (4*A)) +
        T*(2*F + signalMass (momentum_away hc) * (4*A)) + M)*h^q := by
  have h₀ := hh.1
  have hm := signalMass_nonneg hc
  have hn := signalMass_nonneg (momentum_away hc)
  have hp : h^(q+1) ≤ h^q :=
    Real.rpow_le_rpow_of_exponent_ge hh.1 hh.2 (by linarith)
  have hu : s^2 ≤ 1 := pow_le_one₀ hs.1.le hs.2
  have h₁ : T*(2*(B*h^(q+1)))*T ≤ T*(2*B)*T*h^q := by
    rw [show T*(2*B)*T*h^q = T*(2*(B*h^q))*T by ring]
    gcongr
  have h₂ : 4*s^2*(A*h^(q+1)) ≤ 4*A*h^q := by
    rw [show 4*A*h^q = 4*1*(A*h^q) by ring]
    gcongr
  have h₃ : (1/h)*(signalMass (momentum_away hc)*(4*s^2*(A*h^(q+1)))) ≤
      signalMass (momentum_away hc)*(4*A*h^q) := by
    rw [Real.rpow_add h₀,Real.rpow_one,show (1/h)*(signalMass (momentum_away hc)*
      (4*s^2*(A*(h^q*h)))) = signalMass (momentum_away hc)*(4*s^2*(A*h^q)) by field_simp]
    rw [show 4*A*h^q = 4*1*(A*h^q) by ring]
    gcongr
  exact (add_le_add (add_le_add (add_le_add h₁
    (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left h₂ hm)))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hf
      (by norm_num : (0:ℝ) ≤ 2)) h₃) ht)) hz).trans_eq (by ring)

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
