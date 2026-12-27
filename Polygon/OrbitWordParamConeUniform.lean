import Polygon.OrbitWordParamConeRadial

/-! # Normalized single cone windows with uniform positive-frequency estimates -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} {ψ a b ε : ℝ}

/-- A genuine complex weak derivative on a compact interval. -/
structure Gate where
  d : ℝ
  pos : 0 < d
  χ : ℝ → ℂ
  smooth : ContDiff ℝ ∞ χ
  plateau : χ =ᶠ[𝓝 (0:ℝ)] fun _ => 1
  vanishes : χ =ᶠ[𝓝 d] fun _ => 0

def Gate.step (g : Gate) (n : ℕ) (ψ r s h p : ℝ) : ℂ :=
  weakStep n ψ r s g.d g.χ (p/h)

def Gate.normal (g : Gate) (n : ℕ) (ψ r s h p : ℝ) : ℂ :=
  (2 * √(r*s)) • g.step n ψ r s h p

lemma gate_exists {d : ℝ} (hd : 0 < d) : ∃ g : Gate, g.d = d := by
  let c : ContDiffBump (0:ℝ) := ⟨d/3,d/2,by positivity,by linarith⟩
  refine ⟨⟨d,hd,fun t => ↑(c t),Complex.ofRealCLM.contDiff.comp c.contDiff,?_,?_⟩,rfl⟩
  · filter_upwards [Metric.closedBall_mem_nhds (0:ℝ) (show 0 < d/3 by positivity)] with t ht
    rw [c.one_of_mem_closedBall ht,Complex.ofReal_one]
  · filter_upwards [eventually_gt_nhds (show d/2 < d by linarith)] with t ht
    have hc : c.rOut ≤ dist t 0 := by
      rw [dist_zero_right,Real.norm_eq_abs]
      exact ht.le.trans (le_abs_self _)
    rw [c.zero_of_le_dist hc,Complex.ofReal_zero]

theorem Gate.fixed (hn : 5 ≤ n) (hr : 0 < a) (hs : 0 < b)
    (hj : cos (π^2 / wedge n) ≠ cos (π*ψ / wedge n)) (he : 0 < ε) :
    ∃ (g : Gate) (M : ℝ), 0 ≤ M ∧ ∀ h p, 0 < h → ε ≤ p →
      ‖g.normal n ψ a b h p - ↑(cone n ψ)‖ ≤ M*h := by
  obtain ⟨d,hd,hg⟩ := principal_local hn hj hr hs
  obtain ⟨g,rfl⟩ := gate_exists hd
  obtain ⟨M,hM,h⟩ := hg g.χ g.smooth g.plateau.eq_of_nhds g.vanishes.eq_of_nhds ε he
  refine ⟨g,|2*π*√(a*b)| * M,by positivity,fun H p hH hp => ?_⟩
  have e := h H p (2*π*√(a*b)) hH hp
  rw [show 2*π*√(a*b)/π = 2*√(a*b) by field_simp,
    show 2*π*√(a*b)*cone n ψ/(2*π*√(a*b)) = cone n ψ by field_simp] at e
  exact e

/-- Uniform version for moving radii in a compact subinterval of the
positive half-line. The angular datum is fixed at the regular polygon. -/
theorem Gate.uniform (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (hj : cos (π^2 / wedge n) ≠ cos (π*ψ / wedge n)) (he : 0 < ε) :
    ∃ (g : Gate) (M : ℝ), 0 ≤ M ∧ ∀ r ∈ Set.Icc a b, ∀ s ∈ Set.Icc a b,
      ∀ h p, 0 < h → ε ≤ p → ‖g.normal n ψ r s h p - ↑(cone n ψ)‖ ≤ M*h := by
  obtain ⟨d,hd,F,hF⟩ := uniform_front (b:=b) hn ha hj
  obtain ⟨g,rfl⟩ := gate_exists hd
  let A := fun u => deriv (F u) * g.χ
  have hA : ∀ z ∈ box a b ×ˢ Set.Icc 0 g.d, ContDiffAt ℝ ∞ (Function.uncurry A) z := by
    intro z hz
    exact (partial_smooth (hF z.1 hz.1 z.2 hz.2).2.2).mul
      (g.smooth.contDiffAt.comp z (f:=Prod.snd) contDiff_snd.contDiffAt)
  obtain ⟨B,hB,hbound⟩ := uniform_tail hd (box_compact a b) hA
  refine ⟨g,2*b*(B/ε),by positivity,fun r hr s hs h p hh hp => ?_⟩
  have hr' := ha.trans_le hr.1
  have hs' := ha.trans_le hs.1
  have hx : (r,s) ∈ box a b := ⟨hr,hs⟩
  have haF (t : ℝ) (ht : t ∈ Set.Icc 0 g.d) := (hF (r,s) hx t ht).1
  have heq : g.step n ψ r s h p = response (F (r,s)) g.d g.χ (p/h) := by
    unfold Gate.step weakStep response
    congr 1
    apply intervalIntegral.integral_congr
    intro t ht
    rw [Set.uIcc_of_le hd.le] at ht
    dsimp only
    rw [(hF (r,s) hx t ht).2.1]
  have hu : F (r,s) 0 = ↑(cone n ψ / (2*√(r*s))) := by
    rw [(hF (r,s) hx 0 ⟨le_rfl,hd.le⟩).2.1]
    simp only [after,Front.offset,add_zero,sub_self,zero_div,coefficient_zero hn hj hr' hs']
  have hu' : (2*√(r*s)) • F (r,s) 0 = ↑(cone n ψ) := by
    rw [hu,Complex.real_smul,←Complex.ofReal_mul,mul_div_cancel₀ _ (by positivity)]
  rw [Gate.normal,heq,step_response hd haF g.smooth g.plateau.eq_of_nhds
    g.vanishes.eq_of_nhds,smul_add,hu',add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*√(r*s)),mul_assoc (2*b)]
  have hb' := Real.sqrt_le_sqrt (mul_le_mul hr.2 hs.2 hs'.le hb.le)
  rw [←sq,sqrt_sq hb.le] at hb'
  refine mul_le_mul (mul_le_mul_of_nonneg_left hb' (by norm_num)) ?_
    (norm_nonneg _) (by positivity)
  have ht := hbound (r,s) hx (p/h)
  rw [abs_of_pos (div_pos (he.trans_le hp) hh),div_mul_eq_mul_div,div_le_iff₀ hh] at ht
  rw [div_mul_eq_mul_div,le_div_iff₀ he,mul_comm]
  exact (mul_le_mul_of_nonneg_right hp (norm_nonneg _)).trans ht

end Cone

end Polygon.Transfer.NormalForm
