import Polygon.CornerRateDyadic

/-! Deterministic-time past and increment independence from the Wiener
covariance kernel and a Gaussian law on the continuous path space. -/

noncomputable section
namespace Polygon.CornerRate.Motion
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential
open scoped RealInnerProductSpace

attribute [local instance] Polygon.CornerRate.pathSpace Polygon.CornerRate.pathBorel

def past (b : Time) : BridgePath →L[ℝ] BridgePath :=
  ContinuousMap.compCLM ℝ Plane (⟨fun u => min u b,by fun_prop⟩ : C(Time,Time))

def evalAt (b : Time) : BridgePath →L[ℝ] Plane := ContinuousMap.evalCLM ℝ b

def inc (b : Time) := lastLinear - evalAt b

lemma past_apply (b : Time) (γ : BridgePath) (u : Time) :
    past b γ u = γ (min u b) := rfl

lemma past_law (b : Time) (v : Plane) :
    past b (past b (terminalLine v)) = past b (terminalLine v) := by
  ext u : 1
  simp only [past_apply,min_assoc,min_self]

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

/-- The covariance with the evaluation at time b is represented by
the path u ↦ min(u,b) v. -/
structure Wiener (B : Motion L) : Prop where
  gaussian : HasGaussianLaw B.W L.μ
  centered : ∀ θ b, (∫ ω, face θ (B.W ω b) ∂L.μ) = 0
  covar : ∀ (A : BridgePath →L[ℝ] ℝ) (v : Plane) (b : Time),
    cov[A ∘ B.W, (fun ω => ⟪v,B.W ω b⟫); L.μ] = A (past b (terminalLine v))

namespace Wiener
variable (D : B.Wiener)
include D

theorem gaussianPath : B.GaussianPath where
  gaussian := D.gaussian
  centered θ := D.centered θ endpoint
  terminal_cov A v := by
    rw [D.covar]
    congr 1
    ext u : 1
    rw [past_apply,min_eq_left (show u ≤ endpoint from u.property.2)]

theorem independent (b : Time) :
    IndepFun (past b ∘ B.W) (inc b ∘ B.W) L.μ := by
  haveI := L.prob
  apply HasGaussianLaw.indepFun_of_covariance_strongDual
  · exact D.gaussian.map ((past b).prod (inc b))
  intro A F
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective F
  let I := InnerProductSpace.toDual ℝ Plane v
  let Y := I.comp lastLinear
  let Z := I.comp (evalAt b)
  let X := A.comp (past b)
  have he : I ∘ (inc b ∘ B.W) = (Y ∘ B.W) - (Z ∘ B.W) := by
    funext ω
    exact map_sub I (lastLinear (B.W ω)) (evalAt b (B.W ω))
  change cov[X ∘ B.W, I ∘ (inc b ∘ B.W); L.μ] = 0
  rw [he,covariance_sub_right (D.gaussian.map X).memLp_two
    (D.gaussian.map Y).memLp_two (D.gaussian.map Z).memLp_two]
  change cov[X ∘ B.W, (fun ω => ⟪v,B.W ω endpoint⟫); L.μ] -
    cov[X ∘ B.W, (fun ω => ⟪v,B.W ω b⟫); L.μ] = 0
  rw [D.gaussianPath.terminal_cov,D.covar]
  simp only [X,ContinuousLinearMap.comp_apply,past_law,sub_self]

end Wiener
end Polygon.CornerRate.Motion
