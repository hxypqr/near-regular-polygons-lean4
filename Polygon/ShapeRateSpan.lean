import Polygon.JetSpan
import Polygon.HeatJetSpanTime
import Polygon.TailArcArea
import Polygon.TailArcPerimeter
import Polygon.TailArcAngle

/-! # The three geometric coefficients in the span of physical heat jets

Homogeneity extends the estimates on short lines to arbitrary directions.
Finite sampling then tests the whole Taylor polynomial against any algebraic
linear functional. The three short-time limits can therefore be taken in
the scalar quotient, without putting a norm on the ambient function space.
-/
noncomputable section
namespace Polygon.ShapeRate
open Module Filter Topology Real Asymptotics OrbitMark OrbitFactor Tail
open scoped ContDiff

section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F G : E → ℝ}

private lemma jet_add (k : ℕ) (hF : ContDiffAt ℝ ∞ F 0) (hG : ContDiffAt ℝ ∞ G 0) :
    Wave.jet k (F + G) = Wave.jet k F + Wave.jet k G := by
  unfold Wave.jet
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf := hF.of_le (m:=j) (WithTop.coe_le_coe.mpr le_top)
  have hg := hG.of_le (m:=j) (WithTop.coe_le_coe.mpr le_top)
  funext x
  rw [Pi.add_apply,← Wave.coeff_line hf,← Wave.coeff_line hg,← Wave.coeff_line (F:=F+G) (hf.add hg)]
  exact coeff_add (Wave.smooth_line hf x).contDiffWithinAt (Wave.smooth_line hg x).contDiffWithinAt

private lemma jet_scale (k : ℕ) (hF : ContDiffAt ℝ ∞ F 0) (a : ℝ) :
    Wave.jet k (a • F) = a • Wave.jet k F := by
  unfold Wave.jet
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf := hF.of_le (m:=j) (WithTop.coe_le_coe.mpr le_top)
  funext x
  rw [Pi.smul_apply,smul_eq_mul,← Wave.coeff_line hf,← Wave.coeff_line (F:=a • F) (hf.const_smul a)]
  exact coeff_scale (Wave.smooth_line hf x).contDiffWithinAt a

variable [FiniteDimensional ℝ E]

theorem jet_line_rate {f : ℝ → E → ℝ} {c : ℝ}
    (hs : ∀ t, 0 < t → ContDiffAt ℝ ∞ (f t) 0)
    (hline : ∀ j : ℕ, ∀ᶠ x in 𝓝 (0:E), Tendsto
      (fun t => Wave.coeff (fun s : ℝ => f t (s • x)) j / damp c t)
      (𝓝[>] (0:ℝ)) (𝓝 0))
    (k : ℕ) (Λ : Dual ℝ (E → ℝ)) :
    Tendsto (fun t => Λ (Wave.jet k (f t)) / damp c t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hp : ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r := self_mem_nhdsWithin
  have hpart (j : ℕ) (x : E) :
      Tendsto (fun t => Wave.part (f t) j x / damp c t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have ht : Tendsto (fun r : ℝ => r • x) (𝓝[>] 0) (𝓝 0) := by
      have h := (show Continuous (fun r : ℝ => r • x) by fun_prop).tendsto 0
      rw [zero_smul] at h
      exact h.mono_left nhdsWithin_le_nhds
    obtain ⟨r,hr,he⟩ := (hp.and (ht.eventually (hline j))).exists
    have hh := he.const_mul ((r^j)⁻¹)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [hp] with t h
    have hc := (hs t h).of_le (m:=j) (WithTop.coe_le_coe.mpr le_top)
    change (r^j)⁻¹ * (Wave.coeff (f t ∘ Wave.line (r • x)) j / damp c t) = _
    rw [Wave.coeff_line hc,Wave.part_smul,← mul_div_assoc,
      inv_mul_cancel_left₀ (pow_ne_zero _ hr.ne')]
  have hΛ (j : ℕ) : Tendsto (fun t => Λ (Wave.part (f t) j) / damp c t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have h := Wave.apply_limit Λ (f:=fun t => (damp c t)⁻¹ • Wave.part (f t) j)
      (g:=0) (l:=𝓝[>] (0:ℝ)) (fun t => Grid.Degree.scale _ (Wave.part_degree _ _))
      (Grid.Degree.const j 0) (fun x => by
        simpa only [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,div_eq_inv_mul] using hpart j x)
    simpa only [map_smul,smul_eq_mul,map_zero,div_eq_inv_mul] using h
  simpa only [Wave.jet,map_sum,Finset.sum_div,Finset.sum_const_zero] using
    tendsto_finsetSum (Finset.range (k+1)) (fun j _ => hΛ j)

end

variable {n : ℕ} [NeZero n] {R : Body}

set_option maxHeartbeats 750000 in
/-- The scalar physical trace expansion for every linear probe of whole jets.
The denominator is unchanged by passage from the line to the jet. -/
theorem polygon_jet_expansion (hn : 3 ≤ n) (hR : Regular n R) {c : ℝ}
    (hline : ∀ j : ℕ, ∀ᶠ x in 𝓝 (0 : space n), Tendsto (fun t =>
      Wave.coeff (fun s : ℝ => CornerRate.twoTerms (body hn hR (s • x)) t -
        Fan.angleCoeff (s • x)) j / damp c t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (k : ℕ) (Λ : Dual ℝ (space n → ℝ)) :
    JetSpan.TraceExpansion (fun t => Λ (HeatJetSpan.raw hn hR k t))
      ((4*π)⁻¹ • Λ (Wave.jet k (area ∘ body hn hR)))
      ((-(8*√π)⁻¹) • Λ (Wave.jet k (perimeter ∘ body hn hR)))
      (Λ (Wave.jet k (Fan.angleCoeff (n:=n)))) c := by
  let H := fun t (x : space n) => heat (body hn hR x) t
  let A := area ∘ body hn hR
  let L := perimeter ∘ body hn hR
  let C := Fan.angleCoeff (n:=n)
  let f := fun t (x : space n) => CornerRate.twoTerms (body hn hR x) t - C x
  have he (t : ℝ) : f t = H t + ((-(4*π*t)⁻¹) • A +
      ((8*√(π*t))⁻¹ • L + (-1:ℝ) • C)) := by
    funext x
    simp only [H,A,L,C,f,CornerRate.twoTerms,Function.comp_apply,Pi.add_apply,
      Pi.smul_apply,smul_eq_mul,div_eq_inv_mul]
    ring
  have hH (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ (H t) 0 := by
    have h := ((marked_estimates hn hR).heat t ht).div_const (c:=4*π*t)
    have h' : AnalyticAt ℝ (H t) 0 := by
      simpa only [H,Tail.full,U,mul_div_cancel_left₀ _ (by positivity : 4*π*t ≠ 0)] using h
    exact h'.contDiffAt
  have hA : ContDiffAt ℝ ∞ A 0 := area_contDiffAt hn hR
  have hL : ContDiffAt ℝ ∞ L 0 := Fan.perimeter_smooth hn hR
  have hC : ContDiffAt ℝ ∞ C 0 := (Fan.angle_analytic hn).contDiffAt
  have hs (t : ℝ) (ht : 0 < t) : ContDiffAt ℝ ∞ (f t) 0 := by
    rw [he]
    exact (hH t ht).add ((hA.const_smul (-(4*π*t)⁻¹)).add
      ((hL.const_smul ((8*√(π*t))⁻¹)).add (hC.const_smul (-1:ℝ))))
  have hh := jet_line_rate hs hline k Λ
  unfold JetSpan.TraceExpansion
  apply Asymptotics.IsLittleO.isBigO
  apply (isLittleO_iff_tendsto (fun t h => ((damp_pos c t).ne' h).elim)).mpr
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have h₁ : ContDiffAt ℝ ∞ ((-(4*π*t)⁻¹) • A) 0 := hA.const_smul (-(4*π*t)⁻¹)
  have h₂ : ContDiffAt ℝ ∞ ((8*√(π*t))⁻¹ • L) 0 := hL.const_smul ((8*√(π*t))⁻¹)
  have h₃ : ContDiffAt ℝ ∞ ((-1:ℝ) • C) 0 := hC.const_smul (-1:ℝ)
  have h₂₃ : ContDiffAt ℝ ∞ ((8*√(π*t))⁻¹ • L + (-1:ℝ) • C) 0 := h₂.add h₃
  have h₁₂₃ : ContDiffAt ℝ ∞ ((-(4*π*t)⁻¹) • A + ((8*√(π*t))⁻¹ • L + (-1:ℝ) • C)) 0 :=
    h₁.add h₂₃
  rw [he t,jet_add k (hH t ht) h₁₂₃,jet_add k h₁ h₂₃,jet_add k h₂ h₃,
    jet_scale k hA,jet_scale k hL,jet_scale k hC]
  simp only [HeatJetSpan.raw,H,A,L,C,map_add,map_smul,smul_eq_mul,damp,
    Real.sqrt_mul Real.pi_pos.le,mul_inv_rev]
  ring

/-- For every order, the Taylor polynomials of all three geometric
coefficients belong to the span of the unnormalized heat jets on any
nonempty open subset of the positive time axis. -/
theorem polygon_jet_span (hn : 3 ≤ n) (hR : Regular n R) {c : ℝ} (hc : 0 < c)
    (hline : ∀ j : ℕ, ∀ᶠ x in 𝓝 (0 : space n), Tendsto (fun t =>
      Wave.coeff (fun s : ℝ => CornerRate.twoTerms (body hn hR (s • x)) t -
        Fan.angleCoeff (s • x)) j / damp c t) (𝓝[>] (0:ℝ)) (𝓝 0))
    (k : ℕ) {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Wave.jet k (area ∘ body hn hR) ∈ Submodule.span ℝ (HeatJetSpan.raw hn hR k '' I) ∧
    Wave.jet k (perimeter ∘ body hn hR) ∈ Submodule.span ℝ (HeatJetSpan.raw hn hR k '' I) ∧
    Wave.jet k (Fan.angleCoeff (n:=n)) ∈ Submodule.span ℝ (HeatJetSpan.raw hn hR k '' I) := by
  rw [HeatJetSpan.open_span hn hR k ho hi hp]
  let S := Submodule.span ℝ (HeatJetSpan.raw hn hR k '' Set.Ioi 0)
  have hzero (Λ : Dual ℝ (space n → ℝ)) (hΛ : S ≤ Λ.ker) :
      Λ (Wave.jet k (area ∘ body hn hR)) = 0 ∧
      Λ (Wave.jet k (perimeter ∘ body hn hR)) = 0 ∧
      Λ (Wave.jet k (Fan.angleCoeff (n:=n))) = 0 := by
    have hm : ∀ᶠ t in 𝓝[>] (0:ℝ), Λ (HeatJetSpan.raw hn hR k t) ∈ (⊥ : Submodule ℝ ℝ) := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [Submodule.mem_bot]
      exact hΛ (Submodule.subset_span ⟨t,ht,rfl⟩)
    simpa only [Submodule.mem_bot] using
      JetSpan.polygon_classes (polygon_jet_expansion hn hR hline k Λ) hc hm
  refine ⟨?_,?_,?_⟩
  · by_contra h
    obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem h
    exact hΛ (hzero Λ hker).1
  · by_contra h
    obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem h
    exact hΛ (hzero Λ hker).2.1
  · by_contra h
    obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem h
    exact hΛ (hzero Λ hker).2.2

end Polygon.ShapeRate
