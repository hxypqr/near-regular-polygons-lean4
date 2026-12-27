import Polygon.OrbitWordParamConeJetAffine
import Polygon.OrbitWordParamConeJetUncut

/-! # Radial phases in each slot of the exact uncut wall kernel -/


noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}


variable {h p t : ℝ} {W : Slab}

private lemma remove_phase (a b : ℝ) (w : ℂ) :
    (phase a)⁻¹*w = phase b*((phase (a+b))⁻¹*w) := by
  rw [phase_add,mul_inv_rev, mul_assoc,← mul_assoc (phase b),mul_inv_cancel₀
    (show phase b ≠ 0 from Complex.exp_ne_zero _),one_mul]

private lemma shift_jet {f : Plane → ℂ} (hf : ContDiffAt ℝ ∞ f x) (a : ℝ) (j : ℕ) :
    ContDiffAt ℝ ∞ (phase a • f) x ∧
    ‖iteratedFDeriv ℝ j (phase a • f) x‖ = ‖iteratedFDeriv ℝ j f x‖ := by
  refine ⟨contDiffAt_const.smul hf,?_⟩
  rw [iteratedFDeriv_const_smul_apply (contDiffAt_infty.mp hf j),norm_smul,norm_phase,one_mul]

theorem radial_sections {M : ℝ} {j : ℕ}
    (hf : ContDiffAt ℝ ∞ (wallAmplitude W i h p t) (z,x,y))
    (hm : ‖iteratedFDeriv ℝ j (wallAmplitude W i h p t) (z,x,y)‖ ≤ M) :
    let G := fun x y => wallKernel W i z x y h p t
    let f := fun u => (phase (p*dist u (point (i+1) z)/h))⁻¹ * G u y
    let g := fun v => (phase (p*dist v (point (i+1) z)/h))⁻¹ * G x v
    (ContDiffAt ℝ ∞ f x ∧ ‖iteratedFDeriv ℝ j f x‖ ≤ M) ∧
    (ContDiffAt ℝ ∞ g y ∧ ‖iteratedFDeriv ℝ j g y‖ ≤ M) := by
  intro G f g
  let F := wallAmplitude W i h p t
  let q := point (i+1) z
  have hf' : f = phase (p/h*(dist y q-t)) • (fun u => F (z,u,y)) := by
    funext u
    dsimp only [f,F,G,wallAmplitude,cornerTime,q,Pi.smul_apply,smul_eq_mul]
    rw [show p/h*(dist u (point (i+1) z)+dist y (point (i+1) z)-t) =
      p*dist u (point (i+1) z)/h+p/h*(dist y (point (i+1) z)-t) by ring]
    exact remove_phase _ _ _
  have hg' : g = phase (p/h*(dist x q-t)) • (fun v => F (z,x,v)) := by
    funext v
    dsimp only [g,F,G,wallAmplitude,cornerTime,q,Pi.smul_apply,smul_eq_mul]
    rw [show p/h*(dist x (point (i+1) z)+dist v (point (i+1) z)-t) =
      p*dist v (point (i+1) z)/h+p/h*(dist x (point (i+1) z)-t) by ring]
    exact remove_phase _ _ _
  have h₁ : ContDiffAt ℝ ∞ (fun u => F (z,u,y)) x :=
    hf.comp _ (f:=fun u => (z,u,y)) (contDiffAt_const.prodMk (contDiffAt_id.prodMk contDiffAt_const))
  have h₂ : ContDiffAt ℝ ∞ (fun v => F (z,x,v)) y :=
    hf.comp _ (f:=fun v => (z,x,v)) (contDiffAt_const.prodMk (contDiffAt_const.prodMk contDiffAt_id))
  obtain ⟨h₃,h₄⟩ := sections_jet hf j
  obtain ⟨h₅,h₆⟩ := shift_jet h₁ (p/h*(dist y q-t)) j
  obtain ⟨h₇,h₈⟩ := shift_jet h₂ (p/h*(dist x q-t)) j
  rw [hf',hg']
  exact ⟨⟨h₅,h₆.le.trans (h₃.trans hm)⟩,⟨h₇,h₈.le.trans (h₄.trans hm)⟩⟩

end Polygon.Transfer.NormalForm.Sectors
