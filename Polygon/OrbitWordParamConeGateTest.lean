import Polygon.OrbitWordParamConeWeakOperator
import Polygon.OrbitWordParamConeIdentity

/-! # Compact Fourier tests in physical time around the arrival of two rays -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}

structure Slab where
  lo : ℝ
  hi : ℝ
  pos : 0 < lo
  ordered : lo ≤ hi
  χ : ℝ → ℂ
  smooth : ContDiff ℝ ∞ χ
  left : χ =ᶠ[𝓝 lo] fun _ => 0
  right : χ =ᶠ[𝓝 hi] fun _ => 0

namespace Slab

variable (W : Slab)

def test (h p T : ℝ) : Sector.Test where
  lo := W.lo
  hi := W.hi
  pos := W.pos
  ordered := W.ordered
  φ t := W.χ t * phase (p/h*(t-T))
  smooth := by
    have hc := W.smooth
    change ContDiff ℝ 1 (fun t => W.χ t *
      Complex.exp (Complex.ofRealCLM (p/h*(t-T))*Complex.I))
    exact ContDiff.of_le (show ContDiff ℝ ∞ (fun t => W.χ t *
      Complex.exp (Complex.ofRealCLM (p/h*(t-T))*Complex.I)) by fun_prop) (by simp)
  left := by rw [W.left.eq_of_nhds,zero_mul]
  right := by rw [W.right.eq_of_nhds,zero_mul]

structure Captures (D : ℝ) : Prop where
  low : W.lo < D
  high : D < W.hi
  plateau : W.χ =ᶠ[𝓝 D] fun _ => 1

variable {W} {D : ℝ}

def Captures.gate (H : W.Captures D) : Gate where
  d := W.hi-D
  pos := sub_pos.mpr H.high
  χ t := W.χ (D+t)
  smooth := W.smooth.comp (show ContDiff ℝ ∞ (fun t => D+t) by fun_prop)
  plateau := H.plateau.comp_tendsto <| by
    simpa using (show Continuous (fun t : ℝ => D+t) by fun_prop).tendsto 0
  vanishes := W.right.comp_tendsto <| by
    simpa using (show Continuous (fun t : ℝ => D+t) by fun_prop).tendsto (W.hi-D)

lemma Captures.weight (H : W.Captures D) (h p T t : ℝ) :
    (W.test h p T).weight (D+t) =
      -phase (p/h*(D-T)) * deriv (fun x => H.gate.χ x * phase (p/h*x)) t := by
  let f (x : ℝ) := H.gate.χ x * phase (p/h*x)
  have hf : ContDiff ℝ ∞ f := by
    have hc := H.gate.smooth
    change ContDiff ℝ ∞ (fun t => H.gate.χ t *
      Complex.exp (Complex.ofRealCLM (p/h*t)*Complex.I))
    fun_prop
  have he : (fun x => (W.test h p T).φ (D+x)) = fun x => phase (p/h*(D-T)) * f x := by
    funext x
    dsimp only [test,f,gate]
    rw [show p/h*(D+x-T) = p/h*(D-T) + p/h*x by ring,phase_add]
    ring
  rw [Sector.Test.weight,← deriv_comp_const_add (W.test h p T).φ D t,he,
    deriv_const_mul _ (hf.differentiable (by simp) t),neg_mul]

end Slab

end Polygon.Transfer.NormalForm.Cone
