import Polygon.CornerRateReflectedTail

/-! Independence of the pinned path and the terminal point, and the
terminal projection law, from Gaussianity and ordinary Brownian
covariances with the terminal value. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential
open scoped RealInnerProductSpace

attribute [local instance] pathSpace pathBorel

def terminalLine (v : Plane) : BridgePath := ⟨fun t => t.val • v,by fun_prop⟩

lemma pin_line (v : Plane) : pin (terminalLine v) = 0 := by
  ext u : 1
  change u.val • v - u.val • ((1:ℝ) • v) = 0
  rw [one_smul,sub_self]

def pinLinear : BridgePath →L[ℝ] BridgePath where
  toFun := pin
  map_add' f g := by
    ext u : 1
    change f u + g u - u.val • (f endpoint + g endpoint) =
      (f u - u.val • f endpoint) + (g u - u.val • g endpoint)
    rw [smul_add]
    abel
  map_smul' f g := pin_scale g f
  cont := continuous_pin

def lastLinear : BridgePath →L[ℝ] Plane := ContinuousMap.evalCLM ℝ endpoint

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

namespace Motion

structure GaussianPath (B : Motion L) : Prop where
  gaussian : HasGaussianLaw B.W L.μ
  centered : ∀ θ, (∫ ω, B.last θ ω ∂L.μ) = 0
  terminal_cov : ∀ (A : BridgePath →L[ℝ] ℝ) (v : Plane),
    cov[A ∘ B.W, (fun ω => ⟪v,B.W ω endpoint⟫); L.μ] = A (terminalLine v)

namespace GaussianPath
variable (G : B.GaussianPath)
include G

theorem independent :
    IndepFun (fun ω => pin (B.W ω)) (fun ω => B.W ω endpoint) L.μ := by
  apply HasGaussianLaw.indepFun_of_covariance_strongDual
  · exact G.gaussian.map (pinLinear.prod lastLinear)
  intro A D
  obtain ⟨v,rfl⟩ := (InnerProductSpace.toDual ℝ Plane).surjective D
  have h := G.terminal_cov (A.comp pinLinear) v
  rw [ContinuousLinearMap.comp_apply,show pinLinear (terminalLine v) = 0 from pin_line v,
    map_zero] at h
  exact h

theorem terminal (θ : ℝ) : L.μ.map (B.last θ) = gaussianReal 0 1 := by
  let A := ((face θ).toContinuousLinearMap).comp lastLinear
  have hg : HasGaussianLaw (B.last θ) L.μ := G.gaussian.map A
  have hc := G.terminal_cov A (ray 1 θ)
  simp_rw [Contact.ray_inner] at hc
  change cov[B.last θ, B.last θ; L.μ] = face θ ((1:ℝ) • ray 1 θ) at hc
  rw [covariance_self hg.aemeasurable,one_smul,Tangential.eval,sub_self,cos_zero,mul_one] at hc
  rw [hg.map_eq_gaussianReal,G.centered,hc,Real.toNNReal_one]

end GaussianPath
end Motion
end Polygon.CornerRate
