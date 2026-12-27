import Polygon.OrbitHexWaveSommerfeldMergeNorm

/-! Repeated integration by parts for a uniformly dilated compact gate
multiplying a Schwartz function. The bounds are independent of the
translation and do not use a lower bound on the dilation. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Filter Topology Set MeasureTheory Transfer NormalForm.Cone
open scoped ContDiff

lemma gate_compact (W : Slab) : HasCompactSupport (gate W) :=
  HasCompactSupport.intro (isCompact_Icc (a:=W.lo) (b:=W.hi)) fun x hx =>
    indicator_of_notMem (fun h : x ∈ Ioc W.lo W.hi => hx (Ioc_subset_Icc_self h)) _

lemma gate_smooth (W : Slab) : ContDiff ℝ ∞ (gate W) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h₀ (h : W.χ =ᶠ[𝓝 x] fun _ => 0) : ContDiffAt ℝ ∞ (gate W) x := by
    refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [h] with y hy
    by_cases hm : y ∈ Ioc W.lo W.hi <;> simp [gate,hm,hy]
  rcases lt_trichotomy x W.lo with hl|hl|hl
  · refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [eventually_lt_nhds hl] with y hy
    exact indicator_of_notMem (fun h : y ∈ Ioc W.lo W.hi => hy.asymm h.1) _
  · subst x
    exact h₀ W.left
  rcases lt_trichotomy x W.hi with hr|hr|hr
  · refine W.smooth.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hl hr] with y hy
    exact indicator_of_mem (Ioo_subset_Ioc_self hy) _
  · subst x
    exact h₀ W.right
  refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [eventually_gt_nhds hr] with y hy
  exact indicator_of_notMem (fun h : y ∈ Ioc W.lo W.hi => hy.not_ge h.2) _

namespace Dilate

variable (a : SchwartzMap ℝ ℂ) (b : ℝ → ℂ)

def packet (t r : ℝ) (q : ℝ → ℂ) (x : ℝ) := a x * b (t+r*x) * q x

lemma majorant (hb : Continuous b) (hb' : HasCompactSupport b) :
    ∃ F : ℝ → ℝ, Integrable F ∧ (∀ x, 0 ≤ F x) ∧
      ∀ (t r : ℝ) (q : ℝ → ℂ), (∀ x, ‖q x‖ = 1) → ∀ x, ‖packet a b t r q x‖ ≤ F x := by
  obtain ⟨L,hL⟩ := hb'.exists_bound_of_continuous hb
  refine ⟨fun x => ‖a x‖*|L|,a.integrable.norm.mul_const _,fun _ => by positivity,
    fun t r q hq x => ?_⟩
  rw [packet,norm_mul,norm_mul,hq,mul_one]
  exact mul_le_mul_of_nonneg_left ((hL _).trans (le_abs_self L)) (norm_nonneg _)

lemma integrable (hb : Continuous b) (hb' : HasCompactSupport b)
    (t r : ℝ) (q : ℝ → ℂ) (hq : ∀ x, ‖q x‖ = 1) (hc : Continuous q) :
    Integrable (packet a b t r q) := by
  obtain ⟨F,hF,_,hf⟩ := majorant a b hb hb'
  have ha := a.continuous
  have hp : Continuous (packet a b t r q) := by unfold packet; fun_prop
  exact hF.mono' hp.aestronglyMeasurable (Eventually.of_forall (hf t r q hq))

lemma step (hb : ContDiff ℝ ∞ b) (hb' : HasCompactSupport b)
    (t r : ℝ) (q : ℝ → ℂ) (w : ℂ) (hq : ∀ x, ‖q x‖ = 1)
    (hw : ∀ x, HasDerivAt q (q x * w) x) :
    (∫ x, packet a b t r q x) * w =
      -((∫ x, packet (SchwartzMap.derivCLM ℝ ℂ a) b t r q x) +
         (∫ x, packet a (deriv b) t r q x) * (r : ℂ)) := by
  let u (x : ℝ) := a x * b (t+r*x)
  let v (x : ℝ) := SchwartzMap.derivCLM ℝ ℂ a x * b (t+r*x) +
    a x * (deriv b (t+r*x) * (r:ℂ))
  have hu (x) : HasDerivAt u (v x) x := by
    have hg := ((hasDerivAt_id' x).const_mul r).const_add t
    have hf := ((hb.differentiable (by simp)) (t+r*x)).hasDerivAt
    simpa only [Function.comp_def,mul_one,Complex.real_smul,mul_comm (r:ℂ),u,v] using!
      (a.hasDerivAt x).mul (hf.scomp x hg)
  have hc := continuous_iff_continuousAt.mpr (fun x => (hw x).continuousAt)
  have h₀ := integrable a b hb.continuous hb' t r q hq hc
  have h₁ := integrable (SchwartzMap.derivCLM ℝ ℂ a) b hb.continuous hb' t r q hq hc
  have h₂ := (integrable a (deriv b) (hb.continuous_deriv (by simp)) hb'.deriv t r q hq hc).mul_const
    (r:ℂ)
  have hv (x : ℝ) : v x * q x = packet (SchwartzMap.derivCLM ℝ ℂ a) b t r q x +
      packet a (deriv b) t r q x * (r : ℂ) := by unfold v packet; ring
  have H : Integrable (v*q) := (h₁.add h₂).congr (Eventually.of_forall fun x => (hv x).symm)
  have G : Integrable (u * (fun x => q x * w)) :=
    (h₀.mul_const w).congr (Eventually.of_forall fun x => mul_assoc (u x) (q x) w)
  have I := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun x _ => hu x) (fun x _ => hw x) G H h₀
  simp_rw [hv,← mul_assoc] at I
  rw [integral_add h₁ h₂,integral_mul_const,integral_mul_const] at I
  exact I

theorem rapid (hb : ContDiff ℝ ∞ b) (hb' : HasCompactSupport b) (n : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t r : ℝ, |r| ≤ 2*π →
      ∀ (q : ℝ → ℂ) (w : ℂ), (∀ x, ‖q x‖ = 1) → (∀ x, HasDerivAt q (q x * w) x) →
      ‖∫ x, packet a b t r q x‖ * ‖w‖^n ≤ M := by
  induction n generalizing a b with
  | zero =>
    obtain ⟨F,hF,hp,hf⟩ := majorant a b hb.continuous hb'
    refine ⟨∫ x, F x,integral_nonneg hp,fun t r _ q w hq _ => ?_⟩
    rw [pow_zero,mul_one]
    exact norm_integral_le_of_norm_le hF (Eventually.of_forall (hf t r q hq))
  | succ n ih =>
    obtain ⟨M,hM,hm⟩ := ih (SchwartzMap.derivCLM ℝ ℂ a) b hb hb'
    obtain ⟨N,hN,hn⟩ := ih a (deriv b) (ContDiff.deriv' (by simpa using hb)) hb'.deriv
    refine ⟨M+N*(2*π),by positivity,fun t r hr q w hq hw => ?_⟩
    rw [pow_succ',← mul_assoc,← norm_mul,step a b hb hb' t r q w hq hw,norm_neg]
    refine (mul_le_mul_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ ‖w‖^n)).trans ?_
    rw [add_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_right_comm _ |r|]
    exact add_le_add (hm t r hr q w hq hw) (mul_le_mul (hn t r hr q w hq hw) hr
      (abs_nonneg _) hN)

end Dilate
end Polygon.Hexagon.Packet.Spectral.Window

