import Polygon.ShapeRateCurve
import Polygon.ShapeRateLine
import Polygon.ShapeRateSpan
import Polygon.OrbitLowProducts

/-! # Heat coefficients along analytic shape curves

For a fixed parameter curve, the requested coefficient factors through
the finite Taylor polynomial of the observable. The functional on jets
is independent of time and tests the scaled remainder without any loss
in the exponential rate. -/

noncomputable section
namespace Polygon.ShapeRate
open Filter Topology Module OrbitMark OrbitFactor Tail CornerRate Real

section
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {p : ℝ → V}

/-- Extend the coefficient map from analytic germs to an algebraic linear
functional. Only its values on Taylor polynomials will be used. -/
theorem curve_functional (hp : AnalyticAt ℝ p 0) (hp0 : p 0 = 0) (k : ℕ) :
    ∃ L : Dual ℝ (V → ℝ), ∀ f : V → ℝ, AnalyticAt ℝ f 0 →
      L (Wave.jet k f) = Wave.coeff (f ∘ p) k := by
  let S : Submodule ℝ (V → ℝ) := {
    carrier := {f | AnalyticAt ℝ f 0}
    zero_mem' := analyticAt_const
    add_mem' := fun {f g} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) => hf.add hg
    smul_mem' := fun a f (hf : AnalyticAt ℝ f 0) => analyticAt_const.mul hf }
  have hreg (f : S) : regularCoeff k (f.val ∘ p) := by
    have hf : AnalyticAt ℝ f.val (p 0) := by rw [hp0]; exact f.property
    exact ((hf.comp hp).contDiffAt (n:=k)).contDiffWithinAt
  let L : Dual ℝ S := {
    toFun := fun f => Wave.coeff (f.val ∘ p) k
    map_add' := fun f g => coeff_add (hreg f) (hreg g)
    map_smul' := fun a f => coeff_scale (hreg f) a }
  obtain ⟨Λ,hΛ⟩ := L.exists_extend
  refine ⟨Λ,fun f hf => ?_⟩
  rw [coeff_curve_jet hf hp hp0 k]
  exact DFunLike.congr_fun hΛ (⟨Wave.jet k f,Transfer.analytic_jet f k⟩ : S)

end

variable {n : ℕ} [NeZero n] {R : Body} {p : ℝ → space n} {c : ℝ}

/-- A little-oh bound for the coefficient of the physical remainder on every
real-analytic curve in the marked slice through the regular polygon. -/
theorem curve_rate (hn : 3 ≤ n) (hR : Regular n R) (hc : 0 < c)
    (hcut : c < (regularCut n)^2) (hp : AnalyticAt ℝ p 0) (hp0 : p 0 = 0) (k : ℕ) :
    Tendsto (fun t => Wave.coeff (heatRemainder hn hR t ∘ p) k / damp c t)
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨L,hL⟩ := curve_functional hp hp0 k
  apply (jet_line_rate (f:=heatRemainder hn hR)
    (fun _ ht => (heatRemainder_analytic hn hR ht).contDiffAt)
    (line_rate hn hR hc hcut) k L).congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [hL _ (heatRemainder_analytic hn hR ht)]

/-- Section 3 in the normalization of the unscaled heat trace. -/
theorem curve_expansion (hn : 3 ≤ n) (hR : Regular n R) (hc : 0 < c)
    (hcut : c < (regularCut n)^2) (hp : AnalyticAt ℝ p 0) (hp0 : p 0 = 0) (k : ℕ) :
    JetSpan.TraceExpansion
      (fun t => Wave.coeff (fun s => heat (body hn hR (p s)) t) k)
      ((4*π)⁻¹ • Wave.coeff ((area ∘ body hn hR) ∘ p) k)
      ((-(8*√π)⁻¹) • Wave.coeff ((perimeter ∘ body hn hR) ∘ p) k)
      (Wave.coeff (Fan.angleCoeff ∘ p) k) c := by
  obtain ⟨L,hL⟩ := curve_functional hp hp0 k
  have h := polygon_jet_expansion hn hR (line_rate hn hR hc hcut) k L
  rw [hL _ (Low.area_analytic hn hR),hL _ (Fan.perimeter_analytic hn hR),
    hL _ (Fan.angle_analytic hn)] at h
  apply h.congr' _ (Filter.EventuallyEq.refl _ _)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  unfold HeatJetSpan.raw
  rw [hL _ (Sharp.heat_observable hn hR ht).1]
  rfl

/-- Linear recovery of all three geometric jets in an arbitrary open time set. -/
theorem geometric_jet_span (hn : 3 ≤ n) (hR : Regular n R) (k : ℕ)
    {I : Set ℝ} (ho : IsOpen I) (hi : I.Nonempty) (hp : I ⊆ Set.Ioi 0) :
    Wave.jet k (area ∘ body hn hR) ∈ Submodule.span ℝ (HeatJetSpan.raw hn hR k '' I) ∧
    Wave.jet k (perimeter ∘ body hn hR) ∈ Submodule.span ℝ (HeatJetSpan.raw hn hR k '' I) ∧
    Wave.jet k (Fan.angleCoeff (n:=n)) ∈ Submodule.span ℝ (HeatJetSpan.raw hn hR k '' I) := by
  have hc : (0:ℝ) < 0.25 := by norm_num
  have hcut : (0.25:ℝ) < (regularCut n)^2 := by nlinarith [regular_margin hn]
  exact polygon_jet_span hn hR hc (line_rate hn hR hc hcut) k ho hi hp

end Polygon.ShapeRate
