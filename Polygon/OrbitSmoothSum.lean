import Polygon.OrbitSmoothNodes
import Polygon.OrbitSmoothSamples

/-! # Smooth finite spectral calculus from smooth power sums -/
noncomputable section
namespace Polygon
namespace Transfer.Newton
open Real Filter Topology Finset Module
open scoped ContDiff

variable {E Γ : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype Γ]

theorem smooth_sum (z : Γ → E → ℝ)
    (hz : ∀ᶠ x in 𝓝 (0:E), ∀ i, ContinuousAt (z i) x)
    (hp : ∀ j : ℕ, ContDiffAt ℝ ∞ (fun x => ∑ i, (z i x)^j) 0)
    {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiffAt ℝ ∞ (fun x => ∑ i, f (z i x)) 0 := by
  suffices h : Samples (fun x => ∑ i, f (z i x)) from contDiffAt_infty.mpr h.order
  intro ι hι
  obtain ⟨κ,hκ,p,c,hc,he⟩ := nodes (ι × Γ) hf
  let q (u : ι → E) (i : ι × Γ) := z i.2 (u i.1)
  refine ⟨κ,hκ,fun j x => ∑ i, (z i x)^(p j),fun j => c j ∘ q,fun j => hp _,?_⟩
  have hq : ∀ᶠ u in 𝓝 (0 : ι → E), ∀ i j, ContinuousAt (z j) (u i) :=
    eventually_all.mpr fun i => ((continuous_apply i).tendsto (0:ι → E)).eventually hz
  filter_upwards [hq] with u hu
  have hq' : ContinuousAt q u :=
    continuousAt_pi.mpr fun i => (hu i.1 i.2).comp (f := fun t : ι → E => t i.1) (continuous_apply i.1).continuousAt
  refine ⟨fun j => (hc j).continuousAt.comp hq',fun i => ?_⟩
  simp only [Function.comp_apply,smul_eq_mul,mul_sum]
  rw [sum_comm (s := (univ : Finset κ))]
  exact sum_congr rfl fun t _ => he (i,t) (q u)

end Transfer.Newton
end Polygon
