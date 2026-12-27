import Polygon.OrbitSpatialForcingView
import Polygon.OrbitSpatialForcingVelocity

/-! # Uniform loss of at most half a power in the launch remainder -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Set MeasureTheory Filter Topology Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution OrbitMark Metric Shear Shear.Billiard Shear.Billiard.Angular
open scoped ContDiff
variable {n : ℕ} [NeZero n] {z : space n} {K : Body} {p v x ξ y q e d : Plane}
    {s t T r R ε : ℝ} {c w l : List (Fin n)} {i j : Option (Fin n)}
    {u a : ℝ → Ambient} {f : Ambient}

open FourierTransform
open scoped SchwartzMap

theorem launch_remainder (hr : 0 < r) (g : 𝓢(Plane,ℂ)) {q M : ℝ} {k : ℕ} (hM : 0 ≤ M)
    (hk : q+1/2 ≤ k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ b ∈ Ioc (0:ℝ) 1,
      ∀ (x ξ : Plane) (K : Body) (z : space n) (c : List (Fin n)) (i : Option (Fin n)),
      ∀ hh : 0 < h, ∀ hb : 0 < b,
      let W := tube x ξ b hb
      let d := seed hr g hh x ξ
      M*h^k*‖view K z c i (W.position d 0)‖ ≤ D*h^q := by
  let G := ∫ η, ‖(𝓕 g : 𝓢(Plane,ℂ)) η‖
  have hG : 0 ≤ G := integral_nonneg (fun _ => norm_nonneg _)
  refine ⟨M*(2*(G*√π)),by positivity,?_⟩
  intro h hs b ht x ξ K z c i hh hb W d
  have hw : ‖W.position d 0‖ ≤ G*(√h)⁻¹*√π := by
    apply disk_norm (x:=center x ξ 0) (by positivity) (W.pos_mem d 0)
    · intro p
      rw [Windowed.pos,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (tube_unit hb x ξ p 0)).trans
        ((d.field_bound _ _).trans (seed_mass hr g hh x ξ))
    intro p hp
    have hn : p ∉ ball (center x ξ 0) b :=
      fun he => hp (mem_closedBall.mpr ((mem_ball.mp he).le.trans ht.2))
    rw [Windowed.pos,show W.a 0 p = 0 from (tube_zero_out x ξ hb 0 hn).1,zero_mul]
  have hv := (view_bound K z c i _).trans (mul_le_mul_of_nonneg_left hw (by norm_num))
  have he := Real.rpow_le_rpow_of_exponent_ge hh hs.2 hk
  rw [Real.rpow_natCast,Real.rpow_add hh,←Real.sqrt_eq_rpow] at he
  refine (mul_le_mul (mul_le_mul_of_nonneg_left he hM) hv (norm_nonneg _) (by positivity)).trans_eq ?_
  field_simp

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
