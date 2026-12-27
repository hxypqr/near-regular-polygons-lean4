import Polygon.CornerRateKernelTests
import Polygon.CapacityLipRealization

/-! A classical eigenfunction with a zero-extension Dirichlet realization
satisfies the energy equation against every vector of that space. -/

noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Filter Topology Tail.Physical Capacity.Dirichlet CornerRate.Kernel
open scoped ContDiff RealInnerProductSpace

variable {R : Body}

private lemma lap_local {f g : Plane → ℝ} {p : Plane} (h : f =ᶠ[𝓝 p] g) :
    Strict.lap f p = Strict.lap g p := by
  have hd (i : Fin 2) : Strict.D i f =ᶠ[𝓝 p] Strict.D i g := by
    filter_upwards [show fderiv ℝ f =ᶠ[𝓝 p] fderiv ℝ g from h.fderiv] with q hq
    rw [Strict.D, Strict.D, hq]
  have hh (i : Fin 2) : Strict.D i (Strict.D i f) p = Strict.D i (Strict.D i g) p := by
    unfold Strict.D
    exact congrArg (fun L : Plane →L[ℝ] ℝ => L (Strict.axis i)) (hd i).fderiv_eq
  rw [Strict.lap, Strict.lap, Pi.add_apply, Pi.add_apply, hh, hh]

private lemma lap_zero (u : functions R) (p : Plane) (hp : p ∉ interior R.pts) :
    Strict.lap u.val p = 0 := by
  have h : u.val =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hp (u.property.2 h))
  rw [lap_local h]
  have hd (i : Fin 2) : Strict.D i 0 = 0 := by funext y; simp [Strict.D]
  simp [Strict.lap, hd]

private lemma green_swap {u v : Plane → ℝ} (hu : Trials.Smooth u) (hv : Trials.Smooth v) :
    -(∫ y, v y * Strict.lap u y) = -(∫ y, u y * Strict.lap v y) := by
  rw [← Strict.mass_inner hv (Strict.lap_smooth hu), ← Strict.green_smooth hv hu,
    real_inner_comm, Strict.green_smooth hu hv, Strict.mass_inner]

theorem weak_of_classical {f : Plane → ℝ} {w : H R} {μ : ℝ} (hf : ContDiff ℝ ∞ f)
    (he : ⇑(embed R w) =ᵐ[volume] R.pts.indicator f)
    (hl : ∀ p ∈ interior R.pts, Strict.lap f p = -μ * f p) (v : H R) :
    ⟪w,v⟫ = μ * ⟪embed R w,embed R v⟫ := by
  obtain ⟨A,hA⟩ := larger R
  obtain ⟨η,hη,_,hη₁⟩ := Strict.SimpleEnergy.cutoff R.compact hA
  have hv : Trials.Smooth (η * f) := ⟨hη.cd.mul hf,hη.cp.mul_right⟩
  have hm (u : functions R) : ⟪w,test u⟫ = μ * ⟪embed R w,embed R (test u)⟫ := by
    rw [real_inner_comm (test u), real_inner_comm (embed R (test u)), test_green, test_mass]
    have h₁ : (∫ y, embed R w y * Strict.lap u.val y) =
        ∫ y, (η * f) y * Strict.lap u.val y := by
      apply integral_congr_ae
      filter_upwards [he] with p hp
      by_cases h : p ∈ R.pts
      · rw [hp,indicator_of_mem h,Pi.mul_apply,(hη₁ p h).1,one_mul]
      rw [lap_zero u p (fun hi => h (interior_subset hi)),mul_zero,mul_zero]
    rw [h₁, green_swap (smooth_mem u) hv, ← integral_const_mul, ← integral_neg]
    apply integral_congr_ae
    filter_upwards [he] with p hp
    by_cases h : p ∈ interior R.pts
    · have heq : (η * f) =ᶠ[𝓝 p] f := by
        filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy
        rw [Pi.mul_apply,(hη₁ y hy).1,one_mul]
      rw [lap_local heq, hl p h, hp, indicator_of_mem (interior_subset h)]
      ring
    have hu : u.val p = 0 := (notMem_tsupport_iff_eventuallyEq.mp
      (show p ∉ tsupport u.val from fun h' => h (u.property.2 h'))).eq_of_nhds
    rw [hu]
    ring
  obtain ⟨u,hu⟩ := test_dense v
  have h₁ : Tendsto (fun i => ⟪w,test (u i)⟫) atTop (𝓝 ⟪w,v⟫) :=
    tendsto_const_nhds.inner hu
  have h₂ : Tendsto (fun i => μ * ⟪embed R w,embed R (test (u i))⟫) atTop
      (𝓝 (μ * ⟪embed R w,embed R v⟫)) :=
    (tendsto_const_nhds.inner (((embed R).continuous.tendsto v).comp hu)).const_mul _
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall fun i => hm (u i))) h₂

end Polygon.Square.Domain
