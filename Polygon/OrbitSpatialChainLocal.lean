import Polygon.OrbitSpatialChainSupport
import Polygon.OrbitSpatialChainAnalytic

/-! # Transverse stationary phase with all intermediate heights integrated out

The support neighbourhood is chosen before the amplitude. The power of
the error gains one full factor of h over the principal term. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain.Positive
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
variable {m : ℕ}

open Set
open scoped ContDiff

theorem local_stationary {f : V m → V m} {P : V m → ℝ} {b : ℝ}
    (hf : ContDiffAt ℝ ω f 0) (h₀ : f 0 = 0) (hd : 0 < (fderiv ℝ f 0).det)
    (hP : ∀ᶠ x in 𝓝 0, P x = Q (f x) + b) :
    ∃ S ∈ 𝓝 (0:V m), ∀ a : V m → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      tsupport a ⊆ S → ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖(∫ x, phase (P x / h) * a x) -
        phase (b/h) * (factor m h 0 * ((fderiv ℝ f 0).det⁻¹ • a 0))‖ ≤
        √(2*π*h)^m * (h * C) := by
  obtain ⟨g,H⟩ := inverse_exists hf h₀ hd.ne'
  obtain ⟨U,ho,hz,hu,he⟩ := H.change hd.ne' hP
  have hfu : ∀ᶠ x in 𝓝 0, f x ∈ U := hf.continuousAt (ho.mem_nhds (by rwa [h₀]))
  have hc : ∀ᶠ x in 𝓝 0, ContinuousAt f x :=
    (hf.eventually (by simp)).mono fun _ hx => hx.continuousAt
  refine ⟨_,hc.and (hfu.and H.left),?_⟩
  intro a ha hk hs
  obtain ⟨ht,ht'⟩ := transport_smooth ho hu ha hk
    (fun _ hx => (hs hx).1.continuousWithinAt) (fun _ hx => (hs hx).2.1)
  obtain ⟨C,hC,herr⟩ := quadratic _ ht ht'
  refine ⟨C,hC,fun h hh => ?_⟩
  have hsub (x) (hx : x ∉ g '' U) : phase (P x / h) * a x = 0 := by
    have hx' : x ∉ tsupport a := fun hh => hx ⟨f x,(hs hh).2.1,(hs hh).2.2⟩
    rw [image_eq_zero_of_notMem_tsupport hx',mul_zero]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s:=g '' U) hsub,he,← mul_sub,
    norm_mul,norm_phase,one_mul]
  simpa only [H.transport_zero hz,abs_of_pos hd] using herr h hh

end Polygon.Transfer.NormalForm.Sectors.Chain.Positive

