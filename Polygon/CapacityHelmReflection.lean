import Polygon.CapacityHelmInterior
import Polygon.CapacityHelmBoundaryTest
import Polygon.CapacityHelmIsometry
import Polygon.Scaling

/-! Odd reflection across a side by transporting the test function.
The reflected pair of tests vanishes on the entire boundary, so
its restriction is an admissible weak test. -/

noncomputable section
namespace Polygon.Strict.Helm
open MeasureTheory Metric Set Filter Topology
open scoped ContDiff

variable {K : Body} {z : Pair} {Λ : ℝ} {f : Plane → ℝ}

lemma odd_integral (hf : Continuous f) (e : Plane ≃ᵢ Plane) (hi : Function.Involutive e)
    {u : Plane → ℝ} (hu : Trials.Smooth u) :
    (∫ p, (f p - f (e p)) * u p) = ∫ p, f p * (u - u ∘ e) p := by
  have h {g v : Plane → ℝ} (hg : Continuous g) (hv : Trials.Smooth v) :
      Integrable (fun p => g p * v p) :=
    (hg.mul hv.cd.continuous).integrable_of_hasCompactSupport hv.cp.mul_left
  have hs := Scaling.isometry_integral e (fun p => f (e p) * u p)
  simp_rw [show ∀ p, e (e p) = p from hi] at hs
  simp only [Pi.sub_apply,sub_mul,mul_sub]
  have hi' : Integrable (fun p => f (e p) * u p) := h (hf.comp e.continuous) hu
  rw [integral_sub (h hf hu) hi',integral_sub (h hf hu) (h hf (smooth_iso e hu)),← hs]
  rfl

lemma weak_smooth (hz : z ∈ H0 K) (hw : Weak K z Λ) (hf : Continuous f)
    (he : ⇑z.1 =ᵐ[volume] f) (hΛ : 0 ≤ Λ) {x : Plane} (hx : x ∈ interior K.pts) :
    ContDiffAt ℝ ∞ f x := by
  have hh : Equation (interior K.pts) f Λ := by
    intro u hu hs
    have h (v : Plane → ℝ) : (∫ y, f y * v y) = ∫ y, z.1 y * v y :=
      integral_congr_ae (he.symm.mul (EventuallyEq.rfl))
    rw [h,h]
    exact equation_of_weak hz hw _ hu hs
  exact hh.smooth hf hΛ isOpen_interior hx

theorem reflection (hz : z ∈ H0 K) (hw : Weak K z Λ) (hf : Continuous f)
    (he : ⇑z.1 =ᵐ[volume] f) (e : Plane ≃ᵢ Plane) (hi : Function.Involutive e)
    {x : Plane} (hx : e x = x) {r : ℝ}
    (hb : ∀ y ∈ frontier K.pts, y ∈ ball x r → e y = y) :
    Equation (ball x r) (fun p => f p - f (e p)) Λ := by
  intro u hu hs
  have ht (y : Plane) (hy : y ∈ frontier K.pts) : (u - u ∘ e) y = 0 := by
    rw [Pi.sub_apply,Function.comp_apply]
    by_cases hp : y ∈ ball x r
    · rw [hb y hy hp,sub_self]
    have hy' : e y ∉ ball x r := by
      rw [mem_ball,← hx,e.dist_eq]
      exact hp
    rw [(Trials.away (u:=u) (fun h => hp (hs h))).1,
      (Trials.away (u:=u) (fun h => hy' (hs h))).1,sub_self]
  have hl : lap (u - u ∘ e) = lap u - lap u ∘ e := by
    funext p
    rw [lap_sub hu (smooth_iso e hu),lap_iso e hu]
    rfl
  have h (v : Plane → ℝ) : (∫ y, f y * v y) = ∫ y, z.1 y * v y :=
    integral_congr_ae (he.symm.mul (EventuallyEq.rfl))
  rw [odd_integral hf e hi (lap_smooth hu),odd_integral hf e hi hu,← hl,h,h]
  exact boundary_test hz hw (smooth_sub hu (smooth_iso e hu)) ht

end Polygon.Strict.Helm
