import Polygon.Strict
import Polygon.StrictWeak
import Polygon.StrictAverage

/-! Rellich compactness for Dirichlet test functions. Weak convergence
controls the averages on every ball. The translation estimate upgrades
this to convergence in L². Thus only interior regularity is needed for
strict domain monotonicity. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Metric
open scoped Topology ENNReal

lemma weak_subselection (v : ℕ → Scalar) (C : ℝ) (h : ∀ n, ‖v n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ g : Scalar,
      Tendsto (fun p : ℕ × ℕ => inner ℝ g (v (φ p.1) - v (φ p.2))) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,hw⟩ := weak_selection v C h
  refine ⟨φ,hφ,?_⟩
  intro g
  obtain ⟨a,ht⟩ := hw g
  have h₁ : Tendsto (@Prod.fst ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b,b),fun _ h => h.1⟩
  have h₂ : Tendsto (@Prod.snd ℕ ℕ) atTop atTop :=
    tendsto_atTop.2 fun b => eventually_atTop.2 ⟨(b,b),fun _ h => h.2⟩
  have hlim := (ht.comp h₁).sub (ht.comp h₂)
  rw [sub_self] at hlim
  simp only [inner_sub_right]
  exact hlim

variable {K : Body} {B : ℝ} {u : ℕ × ℕ → Plane → ℝ}

lemma window_limit (K : Body) (hu : ∀ p, Trials.Smooth (u p))
    (hm : ∀ p, Trials.mass (u p) ≤ B)
    (hw : ∀ g : Scalar, Tendsto (fun p => inner ℝ g (pair (hu p)).1) atTop (𝓝 0))
    (r : ℝ) :
    Tendsto (fun p => ∫ x in K.pts, (window r (u p) x)^2) atTop (𝓝 0) := by
  suffices Tendsto (fun p => ∫ x in K.pts, (window r (u p) x)^2) atTop
      (𝓝 (∫ _ in K.pts, (0:ℝ))) by simpa using this
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (size r + B)^2)
  · exact Eventually.of_forall fun p => (window_square_integrable (hu p) K r).aestronglyMeasurable
  · filter_upwards with p
    filter_upwards with x
    rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((window_bound (hu p) r x).trans (add_le_add le_rfl (hm p))) 2
  · exact integrableOn_const K.compact.measure_ne_top
  · filter_upwards with x
    have ht := (hw (probe r x)).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    exact ht.congr' (Eventually.of_forall fun p => by rw [← window_inner (hu p) r x])

lemma mass_limit (hu : ∀ p, Trials.Smooth (u p))
    (hs : ∀ p, tsupport (u p) ⊆ interior K.pts)
    (hm : ∀ p, Trials.mass (u p) ≤ B) (he : ∀ p, Trials.energy (u p) ≤ B)
    (hw : ∀ g : Scalar, Tendsto (fun p => inner ℝ g (pair (hu p)).1) atTop (𝓝 0)) :
    ∀ ε > 0, ∀ᶠ p in atTop, Trials.mass (u p) < ε^2 := by
  intro ε hε
  have hB : 0 ≤ B := by
    have h := hm (0,0)
    rw [← pair_mass (hu (0,0))] at h
    exact (sq_nonneg _).trans h
  let r := ε^2 / (2*(B+B+1))
  have hr : 0 < r := by unfold r; positivity
  have hsmall : r*(B+B) < ε^2/2 := by
    unfold r
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith only [sq_pos_of_pos hε]
  have hsize := size_pos hr
  filter_upwards [(window_limit K hu hm hw r).eventually
    (gt_mem_nhds (by positivity : (0:ℝ)<(size r)^2*(ε^2/2)))] with p hp
  have hh := mass_by_windows (hu p) (hs p) hr
  apply (mul_lt_mul_iff_right₀ (sq_pos_of_pos hsize)).mp
  have hr' := (mul_le_mul_of_nonneg_left (add_le_add (hm p) (he p)) hr.le).trans_lt hsmall
  linarith only [hh,hp,mul_lt_mul_of_pos_left hr' (sq_pos_of_pos hsize)]

set_option maxHeartbeats 600000 in
theorem rellich (K : Body) (z : ℕ → Pair) (C : ℝ) (hz : ∀ i, z i ∈ tests K)
    (h₁ : ∀ i, ‖(z i).1‖ ≤ C) (h₂ : ∀ i, ‖(z i).2‖ ≤ C) :
    ∃ (φ : ℕ → ℕ) (f : Scalar), StrictMono φ ∧ Tendsto (fun i => (z (φ i)).1) atTop (𝓝 f) := by
  obtain ⟨φ,hφ,hw⟩ := weak_subselection (fun i => (z i).1) C h₁
  let d := fun p : ℕ × ℕ => z (φ p.1) - z (φ p.2)
  have hd (p : ℕ × ℕ) : ∃ (u : Plane → ℝ) (hu : Trials.Smooth u),
      tsupport u ⊆ interior K.pts ∧ pair hu = d p :=
    (tests K).sub_mem (hz _) (hz _)
  choose u hu hs hp using hd
  have hm (p) : Trials.mass (u p) ≤ (2*C)^2 := by
    rw [← pair_mass (hu p),hp p]
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖(z (φ p.1)).1 - (z (φ p.2)).1‖ ≤ 2*C
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ _) (h₁ _))
  have he (p) : Trials.energy (u p) ≤ (2*C)^2 := by
    rw [← pair_energy (hu p),hp p]
    apply pow_le_pow_left₀ (norm_nonneg _)
    change ‖(z (φ p.1)).2 - (z (φ p.2)).2‖ ≤ 2*C
    rw [two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h₂ _) (h₂ _))
  have hw' : ∀ g : Scalar, Tendsto (fun p => inner ℝ g (pair (hu p)).1) atTop (𝓝 0) := by
    simp_rw [hp]
    exact hw
  have hc : CauchySeq (fun i => (z (φ i)).1) := by
    rw [cauchySeq_iff_tendsto_dist_atTop_0]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [mass_limit hu hs hm he hw' ε hε] with p h
    rw [← pair_mass (hu p),hp p] at h
    rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_norm]
    change ‖(d p).1‖ < ε
    nlinarith
  obtain ⟨f,hf⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨φ,f,hφ,hf⟩

/-- Interior analytic regularity for the homogeneous Helmholtz equation. -/
def InteriorRegularity : Prop :=
  ∀ (K : Body) (z : Pair) (μ₀ : ℝ), z ∈ H0 K → Weak K z μ₀ →
    ∃ f : Plane → ℝ, AnalyticOnNhd ℝ f (interior K.pts) ∧
      ∀ᵐ x ∂volume, x ∈ interior K.pts → f x = z.1 x

theorem Inputs.of_regular (h : InteriorRegularity) : Inputs := ⟨rellich,h⟩

end Polygon.Strict

namespace Polygon

theorem strict_of_regular (reg : Strict.InteriorRegularity) {P K : Body}
    (h : P.pts ⊆ K.pts) (he : eigen K 0 = eigen P 0) : K.pts = P.pts :=
  strict (Strict.Inputs.of_regular reg) h he

end Polygon
