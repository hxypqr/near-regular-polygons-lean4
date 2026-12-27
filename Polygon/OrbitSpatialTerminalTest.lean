import Polygon.OrbitSpatialCoherentDecay
import Polygon.OrbitRouteLiftedPhases

/-! # Terminal radial tests at the final momentum, allowing one more reflection -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular

open Set Real Filter Topology OrbitMark Transfer.Ray Hexagon.Packet.Spectral
open NormalForm NormalForm.Sectors NormalForm.Sectors.Coherent

variable {N : ℕ} [NeZero N] {b D r : ℝ}

theorem terminal_test (m : ℕ) (hb : 0 < b) (hd : b ≤ D)
    (hr : 0 < r) (R q : ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ {z : space N} {K : Body} {ρ t : ℝ} {x ξ : Plane},
    0 < ρ → b/2 < ‖ξ‖ → ‖ξ‖ ≤ 2*D → Transport z K ρ (h^angleExponent m) t x ξ →
    ∃ (c : List (Fin N)) (p u : Plane), Lift z K x ξ c p u ∧
    ∃ (w : List (Fin N)) (y v : Plane), PhysicalSweep z K p u t w y v ∧
    ∀ (s : List (Fin N)), s.length ≤ 1 → ∀ i : Fin N,
      let o := Path.iso z s (point i z)
      dist y o ∈ Icc r R → ∀ κ ∈ Icc (0:ℝ) R,
      ∀ (a : Plane → ℂ) (M : ℝ), 0 ≤ M → BallJets a d M →
      ‖radialIntegral (y-o) (‖ξ‖ • v) (√h) κ a‖ ≤ C*M*h^q*Coherent.weight ξ := by
  let c₀ := b/(64*(1+2*D))
  have hD := hb.trans_le hd
  have hc : 0 < c₀ := by unfold c₀; positivity
  obtain ⟨d,C,hC,hg⟩ := radial_rapid m hc hr R 0 q
  refine ⟨d,C,hC,?_⟩
  filter_upwards [hg,self_mem_nhdsWithin] with h he hh
  change 0 < h at hh
  intro z K ρ t x ξ hρ hlo hhi H
  obtain ⟨c,p,u,hc',w,y,v,hw,_,_,ht⟩ := H
  refine ⟨c,p,u,hc',w,y,v,hw,?_⟩
  intro s hs i o ho κ hk a M hM ha
  have hn : y ≠ o := dist_pos.mp (hr.trans_le ho.1)
  have hu : ‖v‖ = 1 := by
    have hv := congrArg norm (hc'.velocity hw.sweep)
    rw [LinearIsometryEquiv.norm_map,unit_norm (norm_pos_iff.mp ((half_pos hb).trans hlo))] at hv
    exact hv
  have hξ : ‖‖ξ‖ • v‖ = ‖ξ‖ := by rw [norm_smul,hu,mul_one,Real.norm_eq_abs,abs_norm]
  have h₁ := ht s hs y (by rw [dist_self]; positivity) i κ hk.1
  rw [phase_norm hn] at h₁
  have h₂ : c₀*(1+‖ξ‖) ≤ ‖ξ‖/32 := by
    have h₃ := mul_le_mul_of_nonneg_left (add_le_add_right hhi 1) hc.le
    have h₄ : c₀*(1+2*D) = b/64 := by unfold c₀; field_simp
    linarith
  rw [show Coherent.weight ξ = Coherent.weight (‖ξ‖ • v) by simp only [Coherent.weight,hξ]]
  refine he _ _ _ M a (by rwa [←dist_eq_norm]) (by rw [abs_of_nonneg hk.1]; exact hk.2)
    hM ?_ (by rwa [Real.rpow_zero,mul_one])
  rw [hξ]
  refine le_trans ?_ h₁.le
  linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ h^angleExponent m)]

end Polygon.Transfer.Shear.Billiard.Angular
