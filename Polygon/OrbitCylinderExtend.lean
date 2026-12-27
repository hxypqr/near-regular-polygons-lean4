import Polygon.OrbitCylinderProjection
import Polygon.OrbitInnerSpecial
import Polygon.OrbitEdge

/-! # Extending the zero-outer-shear projection from integral inner twists -/
noncomputable section
namespace Polygon.Transfer.Shear.Label
open OrbitMark OrbitMark.Closing Mirror Cylinder Real Polynomial

variable {n : ℕ} [NeZero n] {A : Piece n → Prop} (D : Label n A)

/-- The remaining check on an integral strip only concerns the word at
zero outer shear. No extrapolation to nonintegral collision counts is used. -/
def Strip (hn : 3 ≤ n) : Prop :=
  ∀ (b : ℕ), 0 < b → ∀ x : space n,
    D.numerator (0,b) x = projection (mirrorEdges hn) x (ZMod.finEquiv n D.j) (π/n) (2*n*b)

theorem extend_strip (hn : 3 ≤ n) (hd : D.Strip hn) (x : space n) (y : ℝ) :
    D.numerator (0,y) x = Cylinder.quadratic (mirrorEdges hn) x (ZMod.finEquiv n D.j) (π/n) (2*n*y) := by
  obtain ⟨_,h⟩ := D.polynomial x
  obtain ⟨p,hp⟩ := h.line (0,0) (0,1)
  have hp' (t : ℝ) : p.eval t = D.numerator (0,t) x := by
    simpa using hp t
  let E := mirrorEdges hn
  let L : ℝ[X] := C (2*(n:ℝ)) * Polynomial.X
  let c := cos (2*(π/n))
  let q : ℝ[X] :=
    (1+L*C (1+c))*C (E.length (ZMod.finEquiv n D.j) x) +
    L*C (1+c)*(1+C 2*L)*C (E.mean x) +
    L*C (1-c)*C (E.alternatingPart (ZMod.finEquiv n D.j) x) - L*C (sin (2*(π/n)))*C (E.multiplier (ZMod.finEquiv n D.j) x)
  have hq (t : ℝ) : q.eval t = Cylinder.quadratic E x (ZMod.finEquiv n D.j) (π/n) (2*n*t) := by
    simp only [q,L,c,Cylinder.quadratic,eval_add,eval_sub,eval_mul,eval_C,eval_X,eval_one]
  have he : p = q := by
    apply Polynomial.eq_of_infinite_eval_eq
    have hi : Function.Injective (fun b : ℕ => ((b+1:ℕ):ℝ)) := fun _ _ he =>
      Nat.succ.inj (Nat.cast_injective he)
    apply (Set.infinite_range_of_injective hi).mono
    rintro _ ⟨b,rfl⟩
    change p.eval ((b+1:ℕ):ℝ) = q.eval ((b+1:ℕ):ℝ)
    rw [hp', hq, hd _ (by omega), projection_eq _ _ _ _ (dvd_mul_of_dvd_left (dvd_mul_left n 2) (b+1))]
    push_cast
    rfl
  rw [← hp', he, hq]

end Polygon.Transfer.Shear.Label

