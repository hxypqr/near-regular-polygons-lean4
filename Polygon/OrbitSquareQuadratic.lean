import Polygon.OrbitSquareCoordRows
import Polygon.SquareVerified

/-! # Projection of a two-by-two symmetric splitting

Only the values of the two analytic coefficients at the origin
survive multiplication by a quadratic covariant in the quotient. -/
noncomputable section
namespace Polygon.OrbitFactor.Quad
open Filter Topology
variable {ι : Type} [Fintype ι] {A : Invariants 4 ι}
variable {X Y f g : Slice → ℝ} {B L : ℝ} {xx xy yy p q : Row ι}

theorem HasRow.quadratic
    (hx : HasRow A (fun x => X x ^ 2) 0 xx)
    (hy : HasRow A (fun x => X x * Y x) 0 xy)
    (hz : HasRow A (fun x => Y x ^ 2) 0 yy)
    (hf : HasRow A f B p) (hg : HasRow A g L q) :
    HasRow A (fun x => (X x * f x + Y x * g x)^2) 0
      (B^2 • xx + (2*B*L) • xy + L^2 • yy) := by
  have ht := ((hx.mul hf.sq).add (hy.mul ((hf.scale 2).mul hg))).add (hz.mul hg.sq)
  simp only [zero_smul, zero_add, zero_mul] at ht
  apply ht.congr
  exact Eventually.of_forall fun x => by ring

def unit (i : Fin 7) : Square.Row := Pi.single i 1

def Coordinates (A : Invariants 4 ι) (e : Square.Row ≃ₗ[ℝ] Row ι)
    (s b z u v : Slice → ℝ) : Prop :=
  ∀ i, HasRow A (seven s b z u v i) 0 (e (unit i))

variable {e : Square.Row ≃ₗ[ℝ] Row ι} {s b z u v : Slice → ℝ}

lemma Coordinates.diagonal (h : Coordinates A e s b z u v)
    (hf : HasRow A f B p) (hg : HasRow A g L q) :
    HasRow A (fun x => (b x * f x + (u x ^ 2 - v x ^ 2) * g x)^2) 0
      (e (B^2 • unit 2 + (2*B*L) • unit 3 + L^2 • unit 4)) := by
  simp only [map_add, map_smul]
  exact HasRow.quadratic (X:=b) (Y:=fun x => u x ^2 - v x ^2) (h 2) (h 3) (h 4) hf hg

lemma Coordinates.cross_sq (h : Coordinates A e s b z u v) :
    HasRow A (fun x => (u x * v x)^2) 0 ((-(1:ℝ)/4) • e (unit 4)) := by
  have ht := ((h 4).sub (h 1).sq).scale (-1/4)
  simp only [zero_smul, zero_add, zero_pow (by decide : 2 ≠ 0), sub_zero, mul_zero] at ht
  apply ht.congr
  exact Eventually.of_forall fun x => by
    change (u x * v x)^2 = -1/4 * ((u x^2-v x^2)^2 - (u x^2 + v x^2)^2)
    ring

lemma Coordinates.cross (h : Coordinates A e s b z u v)
    (hf : HasRow A f B p) (hg : HasRow A g L q) :
    HasRow A (fun x => (z x * f x + (u x * v x) * g x)^2) 0
      (e (B^2 • unit 5 + (2*B*L) • unit 6 + L^2 • ((-(1:ℝ)/4) • unit 4))) := by
  simp only [map_add, map_smul]
  have hr : HasRow A (fun x => z x * (u x * v x)) 0 (e (unit 6)) := by
    apply (h 6).congr
    exact Eventually.of_forall fun _ => (mul_assoc ..).symm
  exact HasRow.quadratic (X:=z) (Y:=fun x => u x * v x) (h 5) hr h.cross_sq hf hg

end Polygon.OrbitFactor.Quad
