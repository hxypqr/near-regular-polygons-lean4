import Polygon.OrbitSpatialChainInverse

/-! # Smooth transported amplitudes with a common support neighbourhood -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain.Positive
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
variable {m : ℕ}

open Set
open scoped ContDiff SchwartzMap

lemma quadratic (a : V m → ℂ) (hs : ContDiff ℝ ∞ a) (hk : HasCompactSupport a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖(∫ x, phase (Q x / h) * a x) - factor m h 0 * a 0‖ ≤ √(2*π*h)^m * (h * C) := by
  let e : E m ≃L[ℝ] V m := PiLp.continuousLinearEquiv 2 ℝ (fun _ : I m => ℝ)
  let b : 𝓢(E m, ℂ) := (hk.comp_homeomorph e.toHomeomorph).toSchwartzMap (hs.comp e.contDiff)
  have he : pull b = a := by funext x; rfl
  have h := symbol_schwartz b
  rw [he] at h
  exact ⟨weight (pull (fourierNormal b)),integral_nonneg (fun _ =>
    mul_nonneg (abs_nonneg _) (norm_nonneg _)),fun _ hh => h.stationary hh⟩

variable {f g : V m → V m} {U : Set (V m)} {a : V m → ℂ}

lemma transport_smooth (ho : IsOpen U)
    (hu : ∀ y ∈ U, ContDiffAt ℝ ∞ g y ∧ f (g y) = y ∧ (fderiv ℝ g y).det ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hk : HasCompactSupport a)
    (hf : ContinuousOn f (tsupport a)) (hs : MapsTo f (tsupport a) U) :
    ContDiff ℝ ∞ (transport g U a) ∧ HasCompactSupport (transport g U a) := by
  have hi : IsCompact (f '' tsupport a) := hk.image_of_continuousOn hf
  have ht : tsupport (transport g U a) ⊆ f '' tsupport a := by
    refine closure_minimal ?_ hi.isClosed
    intro y hy
    change transport g U a y ≠ 0 at hy
    have hy' : y ∈ U := by
      by_contra he
      exact hy (indicator_of_notMem he _)
    refine ⟨g y,subset_tsupport _ ?_,(hu y hy').2.1⟩
    intro hz
    exact hy (by simp [transport,hy',hz])
  refine ⟨contDiff_iff_contDiffAt.mpr ?_,hi.of_isClosed_subset isClosed_closure ht⟩
  intro y
  by_cases hy : y ∈ U
  · obtain ⟨hg,_,hd⟩ := hu y hy
    have hc : ContDiffAt ℝ ∞ (fun z => (fderiv ℝ g z).det) y :=
      smooth_det (hg.fderiv_right (by simp))
    refine ((hc.abs hd).smul (ha.contDiffAt.comp y hg)).congr_of_eventuallyEq ?_
    filter_upwards [ho.mem_nhds hy] with z hz
    exact indicator_of_mem hz _
  · have hh : y ∉ tsupport (transport g U a) := fun h => hy (hs.image_subset (ht h))
    exact (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp hh)

end Polygon.Transfer.NormalForm.Sectors.Chain.Positive

