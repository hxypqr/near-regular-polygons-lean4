import Polygon.TailFan
import Polygon.TailComplexBasis
import Polygon.TailPhysicalSpace

/-! # From a real change of variables to the marked heat coefficients

Only identities of the two quadratic forms on the real energy spaces
are needed. Weak eigenfunctions, their normalizations and the complex
change of basis are constructed from the physical spaces. -/
noncomputable section
namespace Polygon.Tail.Physical
open Filter Topology OrbitMark OrbitFactor ContinuousLinearMap
open scoped InnerProductSpace
variable {n : ℕ} [NeZero n] {R K : Body}

omit [NeZero n] in
section
abbrev Blocks (n : ℕ) (R : Body) := Fin n → Fan.Block (CX (H R)) (CX M)

def pull (T : Blocks n R) (z : Fan.Matrices n) (P : H K ≃L[ℝ] H R) : Prop :=
  ∀ u v : H K,
  ⟪CX.realPart (P v),(Fan.forms T z).1 (CX.realPart (P u))⟫_ℂ = (⟪v,u⟫_ℝ : ℂ) ∧
  ⟪CX.realPart (embed R (P v)),(Fan.forms T z).2 (CX.realPart (embed R (P u)))⟫_ℂ =
    (⟪embed K v,embed K u⟫_ℝ : ℂ)

def transfer (P : H K ≃L[ℝ] H R) : CX (H R) ≃L[ℂ] CX (H R) :=
  CX.equiv ((change R K).trans P)

lemma transfer_basis (P : H K ≃L[ℝ] H R) (i : ℕ) :
    transfer P (CX.basis (b R) i) = CX.realPart (P (b K i)) := by
  rw [transfer,CX.basis_apply,CX.equiv_real,ContinuousLinearEquiv.trans_apply,change_b]

lemma gram_test {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
    (J : F →L[ℂ] E) (B : Operators E) (x y : F) (c : ℂ) :
    ⟪x,c • gramCLM J B y⟫_ℂ = c * ⟪J x,B (J y)⟫_ℂ := by
  rw [inner_smul_right]
  exact congrArg (c * ·) (adjoint_inner_right J x (B (J y)))

set_option maxHeartbeats 700000 in
lemma pulled_mode {T : Blocks n R} {z : Fan.Matrices n} {P : H K ≃L[ℝ] H R}
    (hp : pull T z P) (i : ℕ) :
    (Fan.forms T z).1 (transfer P (CX.basis (b R) i)) =
      (eigen K i:ℂ) • gramCLM (CX.lift (embed R)) (Fan.forms T z).2
        (transfer P (CX.basis (b R) i)) := by
  rw [transfer_basis]
  apply coord_ext (CX.basis (b R))
  intro j
  rw [CX.basis_apply]
  erw [gram_test (CX.lift (embed R)) (Fan.forms T z).2 (CX.realPart (b R j))
    (CX.realPart (P (b K i))) (eigen K i:ℂ)]
  let v := P.symm (b R j)
  have h := hp (b K i) v
  have hv : P v = b R j := P.apply_symm_apply _
  rw [hv] at h
  rw [h.1]
  rw [CX.lift_real,CX.lift_real,h.2,← Complex.ofReal_mul]
  apply congrArg Complex.ofReal
  rw [real_inner_comm (b K i) v,weak, real_inner_comm (embed K v) (embed K (b K i))]
end

def ChangeOfVariables (hn : 3 ≤ n) (hR : Regular n R) : Prop :=
  ∃ T : Blocks n R, ∀ᶠ x in 𝓝 (0 : space n),
    ∃ P : H (body hn hR x) ≃L[ℝ] H R, pull T (Fan.chart n x) P

set_option maxHeartbeats 800000 in
theorem ChangeOfVariables.affine {hn : 3 ≤ n} {hR : Regular n R} (h : ChangeOfVariables hn hR) :
    AffineForms hn hR := by
  obtain ⟨T,hT⟩ := h
  refine ⟨CX M,CX (H R),inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,fun i => CX.realPart (e R i),CX.basis (b R),CX.lift (embed R),T,
    CX.ortho (on_mass R),?_,?_⟩
  · intro i
    rw [CX.basis_apply,CX.lift_real,singular,CX.realPart_smul]
  · filter_upwards [hT] with x hx
    obtain ⟨P,hP⟩ := hx
    exact ⟨transfer P,pulled_mode hP⟩

end Polygon.Tail.Physical
