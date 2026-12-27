import Polygon.Erosion

/-! From pathwise geometric bounds to the heat coefficients used in the
exact compactness argument. The linear term and the random majorant are
kept separate. No uniform smallness threshold in the sample is needed. -/
noncomputable section
namespace Polygon.Erosion
open MeasureTheory Filter Topology Real Set
variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}

def deviation (L : Law Ω) (K : Body) (v : Ω → ℝ) (s : ℝ) (ω : Ω) :=
  (sample K s L.path ω - area K + s * v ω) / s^2

structure Bounds (L : Law Ω) (K : Body) where
  length : Ω → ℝ
  outer : Ω → ℝ
  envelope : Ω → ℝ
  length_int : Integrable length L.μ
  outer_int : Integrable outer L.μ
  envelope_int : Integrable envelope L.μ
  mean : (∫ ω, length ω ∂L.μ) = sqrt (π/8)*perimeter K
  measurable : ∀ᶠ s in 𝓝[>] (0:ℝ), AEStronglyMeasurable (deviation L K length s) L.μ
  bound : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᵐ ω ∂L.μ,
    ‖deviation L K length s ω‖ ≤ envelope ω
  /-- Pathwise geometric upper limit, before taking any expectation. -/
  upper : ∀ᵐ ω ∂L.μ, ∀ b, outer ω < b →
    ∀ᶠ s in 𝓝[>] (0:ℝ), deviation L K length s ω < b

namespace Bounds
variable (D : Bounds L K)

def error := deviation L K D.length

theorem integrable : ∀ᶠ s in 𝓝[>] (0:ℝ), Integrable (D.error s) L.μ := by
  filter_upwards [D.measurable,D.bound] with s hm hb
  exact D.envelope_int.mono' hm hb

theorem integral : ∀ᶠ s in 𝓝[>] (0:ℝ), corner K s = ∫ ω, D.error s ω ∂L.μ := by
  haveI := L.prob
  filter_upwards [D.integrable,self_mem_nhdsWithin] with s he (hs : 0 < s)
  have hf := he.const_mul (s^2)
  have hm := D.length_int.const_mul s
  have ha : Integrable (fun _ : Ω => area K) L.μ := integrable_const _
  have h : scaled K s = ∫ ω, s^2 * D.error s ω + area K - s * D.length ω ∂L.μ := by
    rw [L.formula K hs]
    refine integral_congr_ae (Eventually.of_forall ?_)
    intro ω
    change sample K s L.path ω = s^2 * deviation L K D.length s ω + area K - s * D.length ω
    rw [deviation,mul_div_cancel₀ _ (pow_ne_zero 2 hs.ne')]
    ring
  have hh : Integrable (fun ω => s^2 * D.error s ω + area K) L.μ := hf.add ha
  rw [integral_sub hh hm,integral_add hf ha,integral_const_mul,
    integral_const_mul,integral_const,D.mean,probReal_univ,one_smul] at h
  rw [corner,h]
  field_simp
  ring

include D in
theorem linear : Tendsto (slope K) (𝓝[>] 0) (𝓝 (sqrt (π/8)*perimeter K)) := by
  have hc : Tendsto (fun s => s * ∫ ω, D.error s ω ∂L.μ) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun s : ℝ => s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    have ht' := ht.mul_const (∫ ω, D.envelope ω ∂L.μ)
    rw [zero_mul] at ht'
    apply squeeze_zero_norm' _ ht'
    filter_upwards [D.bound,self_mem_nhdsWithin] with s hb (hs : 0 < s)
    rw [norm_mul,Real.norm_of_nonneg hs.le]
    apply mul_le_mul_of_nonneg_left _ hs.le
    exact norm_integral_le_of_norm_le D.envelope_int hb
  have h := hc.const_sub (sqrt (π/8)*perimeter K)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [D.integral,self_mem_nhdsWithin] with s hi (hs : 0 < s)
  rw [← hi,corner,slope]
  field_simp
  ring

theorem average_upper (b : ℝ) (hb : (∫ ω, D.outer ω ∂L.μ) < b) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), corner K s < b := by
  let g (s : ℝ) (ω : Ω) := max (D.error s ω) (D.outer ω)
  have hi : Integrable (fun ω => D.envelope ω + ‖D.outer ω‖) L.μ :=
    D.envelope_int.add D.outer_int.norm
  have hm : ∀ᶠ s in 𝓝[>] (0:ℝ), AEStronglyMeasurable (g s) L.μ := by
    filter_upwards [D.measurable] with s hs
    exact hs.sup D.outer_int.aestronglyMeasurable
  have hbound : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ᵐ ω ∂L.μ,
      ‖g s ω‖ ≤ D.envelope ω + ‖D.outer ω‖ := by
    filter_upwards [D.bound] with s hs
    filter_upwards [hs] with ω hw
    change ‖D.error s ω‖ ≤ D.envelope ω at hw
    unfold g
    rcases le_total (D.error s ω) (D.outer ω) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left ((norm_nonneg _).trans hw)
    rw [max_eq_left h]
    exact hw.trans (le_add_of_nonneg_right (norm_nonneg _))
  have hlim : ∀ᵐ ω ∂L.μ, Tendsto (fun s => g s ω) (𝓝[>] 0) (𝓝 (D.outer ω)) := by
    filter_upwards [D.upper] with ω hw
    apply tendsto_order.2
    constructor
    · intro a ha
      exact Eventually.of_forall fun s => ha.trans_le (le_max_right _ _)
    · intro a ha
      exact (hw a ha).mono fun s hs => max_lt hs ha
  have ht := tendsto_integral_filter_of_dominated_convergence _ hm hbound hi hlim
  filter_upwards [D.integral,D.integrable,hm,hbound,ht.eventually (gt_mem_nhds hb)] with
    s h he hm' hb' hc
  rw [h]
  exact lt_of_le_of_lt (integral_mono he (hi.mono' hm' hb') (fun _ => le_max_left _ _)) hc

theorem equality (h : ∀ᵐ ω ∂L.μ, ∀ᶠ s in 𝓝[>] (0:ℝ), D.error s ω = D.outer ω) :
    Tendsto (corner K) (𝓝[>] 0) (𝓝 (∫ ω, D.outer ω ∂L.μ)) := by
  have ht : ∀ᵐ ω ∂L.μ, Tendsto (fun s => deviation L K D.length s ω)
      (𝓝[>] 0) (𝓝 (D.outer ω)) := by
    filter_upwards [h] with ω hw
    exact tendsto_const_nhds.congr' (hw.mono fun _ he => he.symm)
  exact (tendsto_integral_filter_of_dominated_convergence D.envelope D.measurable
    D.bound D.envelope_int ht).congr' (D.integral.mono fun _ he => he.symm)

end Bounds
end Polygon.Erosion
namespace Polygon.Erosion
open MeasureTheory Filter Topology Real Angles

variable {n : ℕ} {R : Body} {Ξ : Type} [MeasurableSpace Ξ]

/-- Raw geometric input for the unrestricted competitor argument, with
no assumed limits of heat traces or spectral constraints on K. -/
structure Geometry (n : ℕ) (R : Body) (Ξ : Type) [MeasurableSpace Ξ] where
  law : Law Ξ
  normals : ∀ K, NormalData K
  ratio : perimeter R ^ 2 / (4 * area R) = (n:ℝ) * tan (π/n)
  bounds : ∀ K, Bounds law K
  expected : ∀ K, (∫ ω, (bounds K).outer ω ∂law.μ) = (normals K).B
  reference : (normals R).B = (2*π/12)*(target n + 1)
  quadratic : ∀ᵐ ω ∂law.μ, ∀ᶠ s in 𝓝[>] (0:ℝ), (bounds R).error s ω = (bounds R).outer ω

def Geometry.coefficients (D : Geometry n R Ξ) : ErosionInputs n R where
  normals := D.normals
  ratio := D.ratio
  linear K := (D.bounds K).linear
  upper K b hb := (D.bounds K).average_upper b ((D.expected K).trans_lt hb)
  quad := by
    have h := (D.bounds R).equality D.quadratic
    rw [D.expected R,D.reference] at h
    exact h

end Polygon.Erosion
