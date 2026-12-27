import Polygon.OrbitSpatialCoherentGradient
import Polygon.OrbitRoutePacketCases

/-! # Rapid radial decay or geometric transport, simultaneously on the frequency band -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open OrbitMark Tail Shear.Billiard Shear.Billiard.Angular
variable {n : ℕ} [NeZero n] {r R b D : ℝ}

omit [NeZero n] in
lemma center_radius {p x y : Plane} {s : ℝ} (hp : dist p y ∈ Icc r R)
    (hx : dist p x ≤ s) (hs : s ≤ r/2) (hs' : s ≤ 1) :
    ‖x-y‖ ∈ Icc (r/2) (R+1) := by
  rw [←dist_eq_norm]
  constructor
  · linarith [dist_triangle p x y,hp.1]
  linarith [dist_triangle x p y,dist_comm x p,hp.2]

theorem band_rapid (m : ℕ) (hr : 0 < r) (hR : 0 < R)
    (hb : 0 < b) (hd : b ≤ D) (hD : D ≤ R) (β q : ℝ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
    ∀ {z : space n} {K : Body} {i : Fin n} {ρ t : ℝ} {u : FilterMask} {U : Set Plane},
    BandCases z K i ρ (h^angleExponent m) t h u U →
    ∀ x ξ : Plane,
    (∀ κ ∈ Icc b D, ∀ (a : Plane → ℂ) (M : ℝ), 0 ≤ M → BallJets a d (M*h^β) →
      (a ≠ 0 → ∃ p ∈ U, p ∈ K.pts ∧ u.f p ≠ 1 ∧ dist p x ≤ √h ∧
        dist p (point (i+1) z) ∈ Icc r R) →
      ‖radialIntegral (x-point (i+1) z) ξ (√h) (-κ) a‖ ≤ C*M*h^q*weight ξ) ∨
    (b/2 < ‖ξ‖ ∧ ‖ξ‖ ≤ 2*D ∧ Transport z K (ρ/2) (h^angleExponent m) t x ξ) := by
  let c := b/(129*(1+D))
  have hc : 0 < c := by have := hb.trans_le hd; unfold c; positivity
  obtain ⟨d,C,hC,he⟩ := radial_rapid m (half_pos hc) (half_pos hr) (R+1) β q
  have hl : ∀ᶠ h in 𝓝[>] (0:ℝ), √h < min (r/2) 1 :=
    (Real.continuous_sqrt.continuousWithinAt (s:=Ioi (0:ℝ)) (x:=0)).tendsto.eventually
      (gt_mem_nhds (by rw [Real.sqrt_zero]; positivity))
  refine ⟨d,C,hC,?_⟩
  filter_upwards [he,gradient_center m hc (half_pos hr) hR,hl,self_mem_nhdsWithin]
    with h hg hh hu h₀
  change 0 < h at h₀
  intro z K i ρ t u U H x ξ
  rcases H b D hb hd x ξ with h₁|h₂
  · left
    intro κ hk a M hm ha hw
    by_cases hz : a = 0
    · rw [hz]
      simp only [radialIntegral,Pi.zero_apply,mul_zero,integral_zero,norm_zero]
      exact mul_nonneg (by positivity) (weight_nonneg _)
    obtain ⟨p,hp,hk',hu',hx,hy⟩ := hw hz
    obtain ⟨hs,hs'⟩ := lt_min_iff.mp hu
    have hv := center_radius hy hx hs.le hs'.le
    have hκ : |-κ| ≤ R := by
      rw [abs_neg,abs_of_pos (hb.trans_le hk.1)]
      exact hk.2.trans hD
    have hn := dist_pos.mp (hr.trans_le hy.1)
    refine hg _ _ _ _ _ hv (hκ.trans (by linarith)) hm (hh x ξ _ p (-κ) hκ hv.1 hn hx ?_) ha
    convert (h₁ p hp hk' hu' hx κ hk) using 1
    unfold c
    ring
  exact Or.inr h₂

end Polygon.Transfer.NormalForm.Sectors.Coherent
