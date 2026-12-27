import Polygon.StrictMin

/-!
# Strict domain monotonicity of the first Dirichlet eigenvalue

The two single-domain PDE inputs are Rellich compactness and interior
analytic regularity of weak eigenfunctions. No sign of an eigenfunction
or simplicity of the eigenvalue is needed.
-/

noncomputable section
namespace Polygon
namespace Strict
open MeasureTheory Set Metric Filter
open scoped Topology

variable {P K : Body}

/-- A proper nested pair of convex bodies has an open gap in the
interior of the larger body. -/
lemma gap_ball (h : P.pts ⊆ K.pts) (hne : K.pts ≠ P.pts) :
    ∃ (x : Plane) (r : ℝ), 0 < r ∧ ball x r ⊆ interior K.pts \ P.pts := by
  have hn : ¬ interior K.pts ⊆ P.pts := by
    intro hs
    have hc := closure_minimal hs P.compact.isClosed
    rw [K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside,
      K.compact.isClosed.closure_eq] at hc
    exact hne (Set.Subset.antisymm hc h)
  obtain ⟨x,hx,hp⟩ := not_subset.mp hn
  have ho : IsOpen (interior K.pts \ P.pts) := isOpen_interior.sdiff P.compact.isClosed
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp ho x ⟨hx,hp⟩
  exact ⟨x,r,hr,hs⟩

/-- The smaller body's normalized minimizer is a weak eigenfunction
on the larger body if the two first variational eigenvalues agree. -/
lemma extend_minimizer (pde : Inputs) (h : P.pts ⊆ K.pts)
    (he : eigen K 0 = eigen P 0) :
    ∃ z ∈ H0 P, ‖z.1‖ = 1 ∧ z ∈ H0 K ∧ Weak K z (eigen K 0) := by
  obtain ⟨z,hz,hn,hq⟩ := exists_minimizer pde P
  have hz' := extend h hz
  exact ⟨z,hz,hn,hz',weak_of_equality hz' (by rw [hn,hq,he]; ring)⟩

/-- Analytic continuation excludes vanishing on a nonempty open ball. -/
lemma no_zero_ball (pde : Inputs) {z : Pair} {μ₀ : ℝ}
    (hz : z ∈ H0 K) (hn : ‖z.1‖ = 1) (hw : Weak K z μ₀)
    {x : Plane} {r : ℝ} (hr : 0 < r) (hs : ball x r ⊆ interior K.pts)
    (hzero : ∀ᵐ y ∂volume, y ∈ ball x r → z.1 y = 0) : False := by
  obtain ⟨f,hf,heq⟩ := pde.regular K z μ₀ hz hw
  have hae : f =ᵐ[volume.restrict (ball x r)] (fun _ => (0:ℝ)) := by
    apply (ae_restrict_iff' measurableSet_ball).mpr
    filter_upwards [heq,hzero] with y hy hy' h
    exact (hy (hs h)).trans (hy' h)
  have he := Measure.eqOn_open_of_ae_eq hae isOpen_ball
    (hf.continuousOn.mono hs) continuousOn_const
  have hnear : f =ᶠ[𝓝 x] (fun _ => (0:ℝ)) := by
    filter_upwards [ball_mem_nhds x hr] with y hy
    exact he hy
  have hglobal := hf.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    K.convex.interior.isPreconnected (hs (mem_ball_self hr)) hnear
  have h0 : z.1 = 0 := by
    apply Lp.ext
    refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 volume).symm
    filter_upwards [heq,vanish hz] with y hy hzero'
    by_cases h : y ∈ interior K.pts
    · exact (hy h).symm.trans (hglobal h)
    exact hzero' h
  rw [h0,norm_zero] at hn
  exact zero_ne_one hn

end Strict

/-- Equality in first-eigenvalue monotonicity forces equality of the
two nested bodies. -/
theorem strict (pde : Strict.Inputs) {P K : Body}
    (h : P.pts ⊆ K.pts) (he : eigen K 0 = eigen P 0) : K.pts = P.pts := by
  by_contra hne
  obtain ⟨x,r,hr,hs⟩ := Strict.gap_ball h hne
  obtain ⟨z,hz,hn,hz',hw⟩ := Strict.extend_minimizer pde h he
  apply Strict.no_zero_ball pde hz' hn hw hr (hs.trans Set.sdiff_subset)
  filter_upwards [Strict.vanish hz] with y hy hmem
  exact hy (fun hi => (hs hmem).2 (interior_subset hi))

end Polygon
