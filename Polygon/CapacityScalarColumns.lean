import Polygon.CapacityFrameDerivative
import Polygon.CapacityInnerColumns
import Polygon.CapacityLipGradient

/-! Pointwise scalar agreement inside the smaller body suffices for
the column identity in the Dirichlet space. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open MeasureTheory Set Filter Metric Side
open scoped Topology NNReal RealInnerProductSpace

theorem scalar_columns {K A : Body} (M : Restriction K) {c v : Plane} (hv : ‖v‖ = 1)
    {w : space A} {z t : ℝ → ℝ} {r d L : ℝ} (hL : 0 ≤ L)
    {l η : Plane → ℝ} {C D : ℝ≥0} (hl : LipschitzWith C l)
    (hw : ∀ᵐ p ∂volume, inclusion A w p = l p) (hη : Trials.Smooth η)
    (hb : ∀ p ∈ K.pts, |η p| ≤ L ∧ ‖Strict.grad η p‖ ≤ L)
    (hs : ∀ y, frame c v y ∈ interior K.pts → frame c v y ∈ tsupport η → y ∈ box r d)
    (hz : LipschitzWith D z) (ht : EqOn z t (ball edge r))
    (he : ∀ p ∈ interior K.pts, l p = η p * z (axialCoord c v p)) :
    Columns (M.op w.val) c v t r d L := by
  refine M.columns hv hL (fun y => ⟪Strict.grad η (frame c v y),turn v⟫)
    (fun y => η (frame c v y)) (fun y => ⟪Strict.grad η (frame c v y),-v⟫) ?_
  have hF : ∀ᵐ p ∂volume, p ∉ frontier K.pts := by
    rw [ae_iff]
    simpa only [not_not,setOf_mem_eq] using K.convex.addHaar_frontier volume
  have hf := (frame_volume c hv).1.quasiMeasurePreserving
  filter_upwards [hf.ae hF,hf.ae (lip_gradient hl hw),hf.ae hl.ae_differentiableAt,
    Measure.quasiMeasurePreserving_fst.ae hz.ae_differentiableAt] with y h₁ h₂ h₃ h₄
  intro hy
  have hi : frame c v y ∈ interior K.pts := by
    by_contra h
    exact h₁ ⟨subset_closure hy,h⟩
  have hae : ∀ᶠ p in 𝓝 (frame c v y), l p = η p * z (axialCoord c v p) :=
    Eventually.mono (isOpen_interior.eventually_mem hi) he
  rw [h₂]
  constructor
  · intro h
    have hn : frame c v y ∉ tsupport η := fun hp => h (hs y hi hp)
    have hz' : l =ᶠ[𝓝 (frame c v y)] (fun _ => 0) := by
      filter_upwards [hae,notMem_tsupport_iff_eventuallyEq.mp hn] with p hp hq
      rw [hp,hq,Pi.zero_apply,zero_mul]
    rw [Strict.grad,hz'.fderiv_eq,fderiv_const_apply,map_zero]
  intro h
  obtain ⟨hq,hg⟩ := hb _ hy
  refine ⟨(abs_real_inner_le_norm _ _).trans ?_,hq,(abs_real_inner_le_norm _ _).trans ?_,?_⟩
  · rwa [turn_one hv,mul_one]
  · rwa [norm_neg,hv,mul_one]
  have hx : y.1 ∈ ball edge r := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith [h.1.1,h.1.2]
  have hz' : z =ᶠ[𝓝 y.1] t := Eventually.mono (isOpen_ball.eventually_mem hx)
    fun _ hp => ht hp
  rw [← hz'.eq_of_nhds,← hz'.deriv_eq]
  exact grad_trace hv h₃ (hη.cd.differentiable (by simp) _) h₄ hae

end Polygon.Capacity.Dirichlet
