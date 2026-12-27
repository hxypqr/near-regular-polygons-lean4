import Polygon.OrbitHexWaveSommerfeldStrictCompact

/-! Uniform exponential decay of every joint derivative of the angular density. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set Metric CornerRate Hexagon.Packet
open scoped ContDiff


namespace Fold

lemma partial_norm {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ → E → F} {z : ℝ × E}
    (hf : ContDiffAt ℝ ∞ (Function.uncurry f) z) (k : ℕ) :
    ContinuousAt (fun y : ℝ × E => ‖iteratedFDeriv ℝ k (f y.1) y.2‖) z := by
  induction k generalizing F with
  | zero => simpa only [norm_iteratedFDeriv_zero] using! hf.continuousAt.norm
  | succ k ih =>
    have ha : ContDiffAt ℝ ∞ (Function.uncurry (fun p : ℝ × E => f p.1)) (z,z.2) :=
      hf.comp (g:=Function.uncurry f) (f:=fun w : (ℝ × E) × E => (w.1.1,w.2))
        (z,z.2) (by fun_prop)
    have hb : ContDiffAt ℝ ∞ (@Prod.snd ℝ E) z := contDiff_snd.contDiffAt
    have hc : ContDiffAt ℝ ∞ (Function.uncurry (fun p => fderiv ℝ (f p))) z :=
      ha.fderiv hb (m:=∞) (by simp)
    simpa only [norm_iteratedFDeriv_fderiv] using ih hc

variable {a : ℝ} {u : Angle}

lemma norm_eq (hu : Legal u) (ha : a < π/u.1) {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    ‖iteratedFDeriv ℝ k density (u,t)‖ =
      exp (-a*t) * ‖iteratedFDeriv ℝ k (pulse a (1/(1+t))) (u,0)‖ := by
  have hh := hu.positive
  have hc : ContinuousAt (fun z : Angle × ℝ => π/z.1.1) (u,0) :=
    continuousAt_const.div (by fun_prop) hh.ne'
  have he : (fun z => density (z+(0,t))) =ᶠ[𝓝 (u,0)]
      exp (-a*t) • pulse a (1/(1+t)) := by
    filter_upwards [hc.eventually (eventually_gt_nhds ha),
      hc.eventually (eventually_gt_nhds (show 0 < π/u.1 by positivity))] with z h₁ h₂
    exact pulse_eq z h₁ h₂ ht
  have hs : ContDiffAt ℝ ∞ (pulse a (1/(1+t))) (u,0) :=
    (pulse_smooth hu ha (1/(1+t)) 0).comp (u,0)
      (f:=fun z : Angle × ℝ => (1/(1+t),z)) (by fun_prop)
  have he' := (he.iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds
  rw [iteratedFDeriv_comp_add_right,iteratedFDeriv_const_smul_apply
    (hs.of_le (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top))] at he'
  simp only [Prod.mk_add_mk,add_zero,zero_add] at he'
  rw [he',norm_smul,Real.norm_of_nonneg (exp_pos _).le]

end Fold

variable {u : Angle} {a : ℝ}

theorem density_decay_compact {D : Set Angle} (hD : IsCompact D)
    (he : ∀ {θ}, θ ∈ D → Legal θ ∧ a < π/θ.1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ θ ∈ D, ∀ t : ℝ, 0 ≤ t →
      ‖iteratedFDeriv ℝ k density (θ,t)‖ ≤ C * exp (-a*t) := by
  let S := Icc (0:ℝ) 1 ×ˢ D ×ˢ ({0} : Set ℝ)
  have hS : IsCompact S := isCompact_Icc.prod (hD.prod isCompact_singleton)
  have hs : ContinuousOn (fun y : ℝ × Angle × ℝ =>
      ‖iteratedFDeriv ℝ k (Fold.pulse a y.1) y.2‖) S := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := he hy.2.1
    exact (Fold.partial_norm (Fold.pulse_smooth h₁ h₂ y.1 y.2.2) k).continuousWithinAt
  obtain ⟨C,hC⟩ := hS.exists_bound_of_continuousOn hs
  refine ⟨max 0 C,le_max_left ..,fun θ hθ t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := he hθ
  have ht' : 1/(1+t) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,div_le_self zero_le_one (le_add_of_nonneg_right ht)⟩
  have hb := hC (1/(1+t),θ,0) ⟨ht',hθ,rfl⟩
  rw [Real.norm_of_nonneg (norm_nonneg _)] at hb
  rw [Fold.norm_eq h₁ h₂ ht k,mul_comm]
  exact mul_le_mul_of_nonneg_right (hb.trans (le_max_right ..)) (exp_pos _).le

theorem Legal.density_decay (hu : Legal u) (ha : a < π/u.1) :
    ∃ d : ℝ, 0 < d ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      ∀ θ ∈ closedBall u d, ∀ t : ℝ, 0 ≤ t →
        ‖iteratedFDeriv ℝ k density (θ,t)‖ ≤ C * exp (-a*t) := by
  have hc : ContinuousAt (fun z : Angle => π/z.1) u :=
    continuousAt_const.div continuousAt_fst hu.positive.ne'
  obtain ⟨d,hd,he⟩ := nhds_basis_closedBall.mem_iff.mp
    (hu.near.and (hc.eventually (eventually_gt_nhds ha)))
  exact ⟨d,hd,density_decay_compact (isCompact_closedBall ..) (fun {_} hx => he hx)⟩

end Polygon.Transfer.NormalForm.Cone

