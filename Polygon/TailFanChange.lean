import Polygon.TailCell
import Polygon.TailPhysical

/-! # Real forms for the fan
All four fixed operators are defined using the literal triangles
in the reference polygon. -/
noncomputable section
namespace Polygon.Tail.Physical
open OrbitMark OrbitFactor Filter Topology ContinuousLinearMap
open scoped InnerProductSpace

variable {X Y Z : Type}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

lemma assembled (x y : X →L[ℝ] Z) (m : Y →L[ℝ] Z) (u v : X) (w t : Y) :
    ⟪CX.realPart v,(assemble x y m).xx (CX.realPart u)⟫_ℂ = (⟪x v,x u⟫_ℝ : ℂ) ∧
    ⟪CX.realPart v,(assemble x y m).xy (CX.realPart u)⟫_ℂ =
      ((⟪x v,y u⟫_ℝ + ⟪y v,x u⟫_ℝ : ℝ) : ℂ) ∧
    ⟪CX.realPart v,(assemble x y m).yy (CX.realPart u)⟫_ℂ = (⟪y v,y u⟫_ℝ : ℂ) ∧
    ⟪CX.realPart t,(assemble x y m).mass (CX.realPart w)⟫_ℂ = (⟪m t,m w⟫_ℝ : ℂ) := by
  simp only [assemble,CX.lift_real,CX.pairing,ContinuousLinearMap.comp_apply,
    add_apply,inner_add_right,adjoint_inner_right,and_self]

variable {n : ℕ} [NeZero n] {R : Body}

def jac (p : space n) (i : Fin n) : ℝ :=
  (1 + Fan.component i 0 0 p) * (1 + Fan.component i 1 1 p) -
  Fan.component i 0 1 p * Fan.component i 1 0 p

lemma jac_coe (p : space n) (i : Fin n) :
    Fan.det (Fan.chart n p) i = (jac p i : ℂ) := by
  unfold Fan.det jac
  push_cast
  rfl

def FanChange (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  ∀ᶠ x in 𝓝 (0 : space n),
    ∃ P : H (body hn hR x) ≃L[ℝ] H R, pull (block R) (Fan.chart n x) P

variable {hn : 3 ≤ n} {hR : Regular n R}

theorem FanChange.affine (h : FanChange hn hR) : AffineForms hn hR :=
  ChangeOfVariables.affine ⟨block R,h⟩

theorem FanChange.contours (h : FanChange hn hR) : Contours hn hR (Fan.chart n) :=
  h.affine.contours

theorem FanChange.estimates (h : FanChange hn hR) : Estimates hn hR :=
  h.contours.disks.estimates

end Polygon.Tail.Physical
