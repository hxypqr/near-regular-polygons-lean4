import Polygon.OrbitSeamFrame

/-! # Integration by parts on the complement of the stationary tubes

The phase need only be smooth where the amplitude can be nonzero.
A compact parameter set includes both endpoints of the shape arc. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.FastPatch
open Filter Topology Real Set MeasureTheory Hexagon.Packet
open scoped ContDiff
variable {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {K : Set E} {U P : Set W} {φ : W → E → ℝ} {a : W → E → ℂ}
    {d : E}

def reg {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]
    (U : Set W) (K : Set E) (f : W → E → B) :=
  ∀ w ∈ U, ∀ y ∈ K, ContDiffAt ℝ ∞ (Function.uncurry f) (w,y)

def symbol (U : Set W) (K : Set E) (a : W → E → ℂ) :=
  reg U univ a ∧ ∀ w ∈ U, tsupport (a w) ⊆ K

def regular (U : Set W) (K : Set E) (φ : W → E → ℝ) (d : E) :=
  reg U K φ ∧ ∀ w ∈ U, ∀ y ∈ K, fderiv ℝ (φ w) y d ≠ 0

def divide (φ : W → E → ℝ) (d : E) (a : W → E → ℂ) (w : W) (y : E) :=
  a w y / (fderiv ℝ (φ w) y d : ℂ)

def step (d : E) (a : W → E → ℂ) (w : W) (y : E) := fderiv ℝ (a w) y d

lemma partial_smooth {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : W → E → B}
    {w : W} {y : E} (h : ContDiffAt ℝ ∞ (Function.uncurry f) (w,y)) (d : E) :
    ContDiffAt ℝ ∞ (fun z : W × E => fderiv ℝ (f z.1) z.2 d) (w,y) := by
  have he : ∀ᶠ z in 𝓝 (w,y), fderiv ℝ (f z.1) z.2 d =
      fderiv ℝ (Function.uncurry f) z (0,d) := by
    filter_upwards [(h.of_le (show 1 ≤ ∞ by simp)).eventually (by simp)] with z hz
    have hg : HasFDerivAt (fun t : E => (z.1,t))
        ((0 : E →L[ℝ] W).prod (ContinuousLinearMap.id ℝ E)) z.2 :=
      (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
    have hf := (hz.differentiableAt (by simp)).hasFDerivAt.comp z.2 hg
    exact congrArg (fun L : E →L[ℝ] B => L d) hf.fderiv
  exact ((h.fderiv_right (m:=∞) (by simp)).clm_apply contDiffAt_const).congr_of_eventuallyEq he

lemma slice {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] {f : W → E → B}
    {w : W} {y : E} (h : ContDiffAt ℝ ∞ (Function.uncurry f) (w,y)) :
    ContDiffAt ℝ ∞ (f w) y := h.comp y (contDiffAt_const.prodMk contDiffAt_id)

lemma symbol.quotient (ha : symbol U K a) (ho : IsOpen U) (hk : IsClosed K)
    (hp : regular U K φ d) : symbol U K (divide φ d a) := by
  refine ⟨?_,fun w hw => closure_minimal (fun y hy => ha.2 w hw
    (subset_tsupport _ (show a w y ≠ 0 from fun he => hy (by simp [divide,he])))) hk⟩
  intro w hw y _
  by_cases hy : y ∈ K
  · have h₁ := partial_smooth (hp.1 w hw y hy) d
    have h₂ := h₁.inv (hp.2 w hw y hy)
    change ContDiffAt ℝ ∞ (fun z : W × E => a z.1 z.2 / (fderiv ℝ (φ z.1) z.2 d : ℂ)) (w,y)
    simp only [div_eq_mul_inv,← Complex.ofReal_inv]
    exact (ha.1 w hw y trivial).mul (Complex.ofRealCLM.contDiff.contDiffAt.comp _ h₂)
  refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
  filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hw),
    continuousAt_snd.eventually (hk.isOpen_compl.mem_nhds hy)] with z hu hv
  have hz : a z.1 z.2 = 0 := by
    by_contra h
    exact hv (ha.2 _ hu (subset_tsupport _ h))
  simp [Function.uncurry,divide,hz]

lemma symbol.deriv (ha : symbol U K a) (d : E) : symbol U K (step d a) := by
  refine ⟨fun w hw y _ => partial_smooth (ha.1 w hw y trivial) d,fun w hw => ?_⟩
  exact (tsupport_comp_subset (g := fun L : E →L[ℝ] ℂ => L d) (by simp)
    (fderiv ℝ (a w))).trans ((tsupport_fderiv_subset ℝ).trans (ha.2 w hw))

end Polygon.Transfer.NormalForm.Sectors.FastPatch
