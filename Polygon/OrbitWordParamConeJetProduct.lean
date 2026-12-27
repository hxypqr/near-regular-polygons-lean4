import Polygon.OrbitWordParamConeJetTip

/-! # Products of parameter-uniform smooth families on arbitrary compact supports -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

namespace Jet
variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {S : Set X} {R Q : ℝ → X → ℂ}

lemma leibniz {f g : X → ℂ} {x : X} (hf : ContDiffAt ℝ ∞ f x)
    (hg : ContDiffAt ℝ ∞ g x) (j : ℕ) :
    ‖iteratedFDeriv ℝ j (fun y => f y * g y) x‖ ≤
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i f x‖ *
        ‖iteratedFDeriv ℝ (j-i) g x‖ := by
  have hh : ∀ᶠ y in 𝓝 x, ContDiffAt ℝ j f y ∧ ContDiffAt ℝ j g y :=
    ((contDiffAt_infty.mp hf j).eventually (by simp)).and
      ((contDiffAt_infty.mp hg j).eventually (by simp))
  obtain ⟨V,hv,ho,hx⟩ := mem_nhds_iff.mp hh
  have hF : ContDiffOn ℝ j f V := fun y hy => (hv hy).1.contDiffWithinAt
  have hG : ContDiffOn ℝ j g V := fun y hy => (hv hy).2.contDiffWithinAt
  have he := norm_iteratedFDerivWithin_mul_le hF hG ho.uniqueDiffOn hx (n:=j) le_rfl
  simpa only [iteratedFDerivWithin_of_isOpen _ ho hx] using he

lemma Uniform.mul (hR : Uniform S R) (hQ : Uniform S Q) :
    Uniform S (fun q x => R q x * Q q x) := by
  refine ⟨fun q x hx => (hR.smooth q x hx).mul (hQ.smooth q x hx),fun j => ?_⟩
  choose A hA ha using hR.bound
  choose B hB hb using hQ.bound
  refine ⟨∑ i ∈ Finset.range (j+1), (j.choose i : ℝ) * A i * B (j-i),
    Finset.sum_nonneg (fun i _ => mul_nonneg (mul_nonneg (by positivity) (hA i)) (hB _)),
    fun q x hx => ?_⟩
  refine (leibniz (hR.smooth q x hx) (hQ.smooth q x hx) j).trans (Finset.sum_le_sum ?_)
  intro i _
  gcongr
  · exact mul_nonneg (by positivity) (hA i)
  · exact ha i q x hx
  · exact hb (j-i) q x hx

end Jet

end Polygon.Transfer.NormalForm.Cone.Slab
