import Polygon.OrbitSquareCoeffIntegral

/-! # Pointwise expansion of the pulled-back pencil -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open MeasureTheory Filter Topology Square Square.Domain Tail.Physical
open scoped RealInnerProductSpace
variable {R : Body}

def pulled (x : Params) (t : ℝ) (F G : H R) (p : Plane) :=
  Physical.metric (Physical.column₁ (curve x t) p) (Physical.column₂ (curve x t) p)
    (dx F p) (dy F p) (dx G p) (dy G p) / Physical.density (curve x t) p

def mass (x : Params) (t : ℝ) (F G : H R) (p : Plane) :=
  Physical.density (curve x t) p * (embed R F p * embed R G p)

lemma metric_coeff (a b : Plane) (u v y z J : ℝ) :
    Physical.metric a b u v y z / J =
      (⟪b,b⟫ / J) * u * y + (-⟪a,b⟫ / J) * (u*z+v*y) + (⟪a,a⟫ / J) * v * z := by
  unfold Physical.metric
  ring

set_option maxHeartbeats 800000 in
theorem pointwise (R : Body) (x : Params) (Λ : ℝ) :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ (F G : H R) (p : Plane), p ∈ R.pts →
      pulled x t F G p = base Λ F G p + t * lin x Λ F G p + t^2 * quad x Λ F G p +
        t^3 * rest x Λ t F G p + Λ * mass x t F G p := by
  filter_upwards [expansion_entries R x] with t ht F G p hp
  obtain ⟨h₁,h₂,h₃,h₄⟩ := ht p hp
  rw [pulled,metric_coeff,h₁,h₂,h₃,mass,h₄]
  unfold base lin quad rest expr dRem mRem
  ring

lemma mass_int (x : Params) : ∀ᶠ t in 𝓝 (0:ℝ), ∀ F G : H R, IntegrableOn (mass x t F G) R.pts := by
  filter_upwards [density_eq x] with t ht F G
  have hc : Continuous (fun p => Physical.density (curve x t) p) := by
    simp only [ht,det_rem]
    have := (uniform_d R x).1 t
    fun_prop
  have h := weighted_product (R:=R) hc.continuousOn
    (Lp.memLp (embed R F)) (Lp.memLp (embed R G))
  unfold mass
  simpa only [mul_assoc,IntegrableOn] using h

end Polygon.OrbitFactor.Quad.Weighted
