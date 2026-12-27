import Polygon.OrbitSpatialWaveProjection

/-! # Variation of the exact sine propagator tested on one complex Dirichlet mode -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Evolution
open Real Set Filter Topology
open scoped InnerProductSpace
variable {K : Body} {T t : ℝ}

def test (w T : ℝ) (u v : ℝ → ℂ) (s : ℝ) :=
  (↑(cos ((T-s)*w)) : ℂ) * u s + ↑(fiber w (T-s)) * v s

lemma test_deriv {w : ℝ} (hw : 0 < w) {u v : ℝ → ℂ} {g : ℂ}
    (hu : HasDerivAt u (v t) t)
    (hv : HasDerivAt v (g - (w:ℂ)^2 * u t) t) :
    HasDerivAt (test w T u v) ((fiber w (T-t):ℂ) * g) t := by
  have he := ((hasDerivAt_id' t).const_sub T).mul_const w
  have hd := (he.cos.ofReal_comp.mul hu).add
    ((he.sin.div_const w).ofReal_comp.mul hv)
  convert! hd using 1
  simp only [fiber,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_one]
  have h₀ : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp
  ring

lemma free_phase {w : ℝ} (hw : 0 < w) (T : ℝ) (a : ℂ) :
    (↑(cos (T*w)) : ℂ) * a + ↑(fiber w T) * (-(w:ℂ)*Complex.I*a) =
      phase (-T*w) * a := by
  rw [phase,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin,neg_mul T w,cos_neg,sin_neg,
    fiber,Complex.ofReal_div,Complex.ofReal_neg]
  have h₀ : (w:ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp

end Polygon.Hexagon.Packet.Spectral.Evolution
