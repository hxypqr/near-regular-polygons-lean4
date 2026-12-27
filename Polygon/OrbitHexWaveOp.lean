import Polygon.OrbitHexWavePencil
import Polygon.OrbitHexWaveExp
import Polygon.OrbitHexWaveCompress

/-! The compressed resolvent and the half-phase. Both the fixed
complex neighbourhood and the norm bound are independent of h. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Tail ContinuousLinearMap
open scoped InnerProductSpace NNReal ComplexConjugate

variable {F E : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Real

variable (J : F →L[ℂ] E) (A : Operators F) (B : Operators E) (h : ℝ)

def contraction := Ring.inverse (pencil J A B h) *
    ((↑((h^2)⁻¹:ℝ):ℂ) • gramCLM J B)

def waveOp (k : ℤ) := NormedSpace.exp
    (((↑(π * (k:ℝ)):ℂ) * Complex.I) • contraction J A B h)

def halfPhase (k : ℤ) (v : ℝ) := (v:ℂ) * phase (π * k * v)

lemma halfPhase_square (k : ℤ) (v : ℝ) : (halfPhase k v)^2 = v^2 • e k v := by
  rw [halfPhase,mul_pow,pow_two (phase _),← phase_add,e,Complex.real_smul,Complex.ofReal_pow]
  congr 2
  ring

lemma halfPhase_norm (k : ℤ) (v : ℝ) : ‖halfPhase k v‖^2 = v^2 := by
  rw [halfPhase,norm_mul,norm_phase,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem contraction_norm [Nontrivial F] (ha : ‖A - 1‖ ≤ 1/2) (hb : ‖B - 1‖ ≤ 1/2)
    (hA : ‖A‖ ≤ 2) : ‖contraction J A B h‖ ≤ 5 := by
  obtain ⟨hu,hi⟩ := pencil_inverse J h ha hb
  have he : contraction J A B h = 1 - Ring.inverse (pencil J A B h) * A := by
    rw [eq_sub_iff_add_eq,contraction,← mul_add,add_comm]
    exact Ring.inverse_mul_cancel _ hu
  rw [he]
  refine (norm_sub_le _ _).trans ?_
  have hr := (norm_mul_le (Ring.inverse (pencil J A B h)) A).trans
    (mul_le_mul hi hA (norm_nonneg _) (by norm_num))
  rw [norm_one]
  linarith

theorem waveOp_norm [Nontrivial F] (ha : ‖A - 1‖ ≤ 1/2) (hb : ‖B - 1‖ ≤ 1/2)
    (hA : ‖A‖ ≤ 2) (k : ℤ) :
    ‖waveOp J A B h k‖ ≤ Real.exp (5*π*width k) := by
  have hw : |(k:ℝ)| ≤ width k := by unfold width;split <;> simp_all
  have hp := Real.pi_pos
  refine (exp_norm_le _).trans (Real.exp_le_exp.mpr ?_)
  rw [norm_smul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_mul,abs_of_pos hp]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hw hp.le)
    (contraction_norm J A B h ha hb hA) (norm_nonneg _) (mul_nonneg hp.le (width_pos _).le)).trans ?_
  exact le_of_eq (by ring)

theorem contraction_eigen (hu : IsUnit (pencil J A B h)) {x : F} {y : ℝ}
    (hh : 0 < h) (hy : 0 < y) (hx : A x = (y:ℂ) • gramCLM J B x) :
    contraction J A B h x = (compress h y:ℂ) • x := by
  have hp : pencil J A B h x = ((y:ℂ) + ↑((h^2)⁻¹:ℝ)) • gramCLM J B x := by
    rw [pencil,add_apply,smul_apply,hx,add_smul]
  have he : (compress h y:ℂ) * ((y:ℂ) + ↑((h^2)⁻¹:ℝ)) = ↑((h^2)⁻¹:ℝ) := by
    rw [← Complex.ofReal_add,← Complex.ofReal_mul]
    congr 1
    unfold compress
    field_simp
    ring
  have hi : Ring.inverse (pencil J A B h) (pencil J A B h x) = x := by
    change (Ring.inverse (pencil J A B h) * pencil J A B h) x = _
    rw [Ring.inverse_mul_cancel _ hu]
    rfl
  change Ring.inverse (pencil J A B h) ((↑((h^2)⁻¹:ℝ):ℂ) • gramCLM J B x) = _
  rw [← he,mul_smul,← hp,map_smul,hi]

theorem waveOp_eigen (hu : IsUnit (pencil J A B h)) {x : F} {y : ℝ}
    (hh : 0 < h) (hy : 0 < y) (hx : A x = (y:ℂ) • gramCLM J B x) (k : ℤ) :
    waveOp J A B h k (contraction J A B h x) = halfPhase k (compress h y) • x := by
  have hd := contraction_eigen J A B h hu hh hy hx
  have hs : waveOp J A B h k x = phase (π * k * compress h y) • x := by
    apply exp_eigen
    rw [smul_apply,hd,smul_smul,Complex.ofReal_mul]
    congr 1
    push_cast
    ring
  rw [hd,map_smul,hs,smul_smul,halfPhase]

end Polygon.Hexagon.Packet
