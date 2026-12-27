import Polygon.SharpTruncateUniformBound

/-! # Classical representatives and their pointwise bounds -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open Set Tail.Physical CornerRate.Kernel
open scoped RealInnerProductSpace

open Strict.Helm Set
variable {P : Body} (D : Basis P P P)

theorem smooth_sup (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ∃ f : Plane → ℝ, (∀ᵐ p ∂volume, p ∈ interior P.pts → D.modes.u j p = f p) ∧
      (∀ x ∈ P.pts, |f x| ≤ cost t * exp (t*eigen P j)) ∧
      ∀ S : Bessel.Chart, Corner.Fits P S → S.Classical f (eigen P j) := by
  let z := realize P (mode D j)
  have hz : z ∈ Strict.H0 P := pair_mem _
  have hw : Strict.Weak P z (eigen P j) := mode_weak D j
  have hΛ := (eigen_pos P j).le
  obtain ⟨L,hL⟩ := Strict.weak_lipschitz |eigen P j| 1
  obtain ⟨g,hg,he⟩ := hL hz hw le_rfl (mode_norm D j).le
  let f := prolong P g
  have hr : ∀ᵐ p ∂volume, p ∈ interior P.pts → z.1 p = f p := by
    filter_upwards [he] with p hp hi
    exact hp.trans (prolong_equal _ _ (interior_subset hi)).symm
  have hm : Corner.RegularMode P f L := by
    constructor
    · intro x hx y hy
      rw [show f x = g x from prolong_equal _ _ hx,show f y = g y from prolong_equal _ _ hy]
      exact hg x y
    exact fun p hp hn => (prolong_smooth hz hw hg.continuous he hΛ hp hn).of_le (by decide)
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← mode_scalar D j]
    exact hr
  · have hy := mode_sup hz hw ht
    rw [mode_norm,mul_one] at hy
    intro x hx
    rw [show f x = g x from prolong_equal _ _ hx]
    by_contra! hh
    have hu : {y | cost t * exp (t * eigen P j) < |g y|} ∈ 𝓝 x :=
      hg.continuous.abs.continuousAt (lt_mem_nhds hh)
    have hz' : ∀ᵐ y ∂volume, ¬cost t * exp (t * eigen P j) < |g y| := by
      filter_upwards [hy,he] with y h₁ h₂
      rw [←h₂]
      exact h₁.not_gt
    apply (Measure.measure_pos_of_mem_nhds volume hu).ne'
    simpa using (ae_iff.mp hz')
  intro S hS
  have hd := hS.smoothSides hm
    (Corner.zero_trace hz hm.lip.continuousOn hr hg.continuous he.symm)
  refine ⟨hd.continuous,hd.regular,hd.left,hd.right,?_⟩
  intro r h t ht
  exact Strict.local_helmholtz hz (fun _ hy => hw _ ((Strict.tests P).le_topologicalClosure hy))
    hr (hS.inside (S.point_mem_cut h ht)) (hd.regular _ h _ (Ioo_subset_Icc_self ht))

end Polygon.Sharp.Truncate


