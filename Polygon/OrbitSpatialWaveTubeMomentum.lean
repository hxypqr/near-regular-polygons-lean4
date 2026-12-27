import Polygon.OrbitSpatialWaveTubeBandJets
import Polygon.OrbitSpatialForcingMode

/-! # Time differentiation commutes with the filter up to a rapidly decaying edge term -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Tail Real Set MeasureTheory Filter Topology Metric Hexagon.Packet Hexagon.Packet.Spectral
open Hexagon.Packet.Spectral.Evolution Strict Transfer.Ray
open scoped ContDiff SchwartzMap

variable {r b : ℝ} {C : Cutoff}

theorem band_tube_velocity (hr : 0 < r) (hc : Away C) (R T : ℝ) (g : 𝓢(Plane,ℂ))
    (m : ℕ) (hb : 0 < b) (q : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
      ∀ x ξ : Plane, ‖ξ‖ ∈ Icc r R →
      let w := tube x ξ (b*h^angleExponent m) (by positivity)
      ∀ t : ℝ, |t| ≤ T →
      ‖w.velocity (bandSeed hr hc g hh x ξ) t -
        (-Complex.I/(h:ℂ)) • w.position (bandSeed hr (momentum_away hc) g hh x ξ) t‖ ≤ C*h^q := by
  obtain ⟨A,hA,ha⟩ := tube_cost
  obtain ⟨D,hD,hd⟩ := bandSeed_spatial hr hc R T g m 0 (show 0 < b/4 by positivity) (q+2)
  refine ⟨A*D*√π,by positivity,?_⟩
  filter_upwards [hd,tube_scales m hb] with h he hs hh x ξ hξ w t ht
  let l := b*h^angleExponent m
  have hl : 0 < l := by unfold l; positivity
  have hu : l ≤ 1 := hs.2
  let d := bandSeed hr hc g hh x ξ
  let v := bandSeed hr (momentum_away hc) g hh x ξ
  let c := -Complex.I/(h:ℂ)
  let f := fun p => w.b t p * d.field t p
  have heq : ⇑(w.velocity d t - c • w.position v t) =ᵐ[volume] f := by
    filter_upwards [Lp.coeFn_sub (w.velocity d t) (c • w.position v t),
      Lp.coeFn_smul c (w.position v t),w.velocity_ae d t,w.position_ae v t] with p hp hp' hd' hv'
    have hm : d.dt.field t p = c * v.field t p := momentum_field hr hc g hh x ξ p t
    rw [hp,Pi.sub_apply,hp',Pi.smul_apply,hd',hv',Windowed.vel,Windowed.pos,hm,smul_eq_mul]
    unfold f
    ring
  have hsupp (p : Plane) (hp : p ∉ closedBall (center x ξ t) 1) : f p = 0 :=
    mul_eq_zero_of_left (tube_zero_out x ξ hl t
      (fun h => hp (mem_closedBall.mpr ((mem_ball.mp h).le.trans hu)))).2.1 _
  have hw : Continuous (w.b t) := w.hb.comp (continuous_const.prodMk continuous_id)
  have hf : MemLp f 2 volume := (hw.mul (d.smooth t).continuous).memLp_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall _ _) hsupp)
  have he' : w.velocity d t - c • w.position v t = hf.toLp f :=
    Lp.ext (heq.trans hf.coeFn_toLp.symm)
  rw [he',show A*D*√π*h^q = (A*D*h^q)*√π by ring]
  refine disk_norm (x:=center x ξ t) (by positivity) hf ?_ hsupp
  · intro p
    by_cases hp : dist p (center x ξ t) < l/4
    · rw [show f p = 0 from mul_eq_zero_of_left (tube_inner x ξ hl t hp).2.1 _,norm_zero]
      positivity
    have hv := he hh x ξ hξ t ht p (by unfold l at hp; linarith)
    rw [norm_iteratedFDeriv_zero] at hv
    have hh' : A/l^2 ≤ A/h^2 :=
      div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ hh.le hs.1 2)
    rw [show f p = w.b t p * d.field t p from rfl,norm_mul]
    refine (mul_le_mul ((ha x ξ hl hu t p).2.2.1.trans hh') hv (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.rpow_add hh,Real.rpow_two]
    field_simp


end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

