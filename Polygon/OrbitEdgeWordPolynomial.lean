import Polygon.OrbitEdgeWord
import Polygon.OrbitReynolds

/-! # Polynomiality of the developed length numerator

Scalar and vector polynomiality are stable under segment composition
and the quadratic loop formula. Pairing endpoint displacement with its
first variation gives the numerator on the two shear parameters.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
open Module OrbitMetric

abbrev ScalarPoly (f : ℝ × ℝ → ℝ) : Prop := f ∈ polys (ℝ × ℝ)

def VectorPoly (f : ℝ × ℝ → Plane) := ∀ L : Dual ℝ Plane, ScalarPoly (fun z => L (f z))

variable {V : Type} [AddCommGroup V] [Module ℝ V]
    {f g : ℝ × ℝ → Plane} {s t : ℝ × ℝ → ℝ}

theorem scalar_const (c : ℝ) : ScalarPoly (fun _ => c) :=
  (polys _).algebraMap_mem c

theorem scalar_count (m : ℤ × ℤ) : ScalarPoly (fun z => count m z) :=
  Algebra.subset_adjoin ⟨count m,rfl⟩

theorem scalar_add (hs : ScalarPoly s) (ht : ScalarPoly t) :
    ScalarPoly (fun z => s z + t z) := (polys _).add_mem hs ht

theorem scalar_mul (hs : ScalarPoly s) (ht : ScalarPoly t) :
    ScalarPoly (fun z => s z * t z) := (polys _).mul_mem hs ht

theorem scalar_quad (hs : ScalarPoly s) : ScalarPoly (fun z => s z * (s z - 1) / 2) := by
  simp only [div_eq_mul_inv,sub_eq_add_neg]
  exact scalar_mul (scalar_mul hs (scalar_add hs (scalar_const _))) (scalar_const _)

theorem vector_const (v : Plane) : VectorPoly (fun _ => v) := fun L => scalar_const (L v)

theorem VectorPoly.add (hf : VectorPoly f) (hg : VectorPoly g) :
    VectorPoly (fun z => f z + g z) := by
  intro L
  simp only [map_add]
  exact scalar_add (hf L) (hg L)

theorem VectorPoly.smul (hf : VectorPoly f) (hs : ScalarPoly s) :
    VectorPoly (fun z => s z • f z) := by
  intro L
  simp only [map_smul,smul_eq_mul]
  exact scalar_mul hs (hf L)

theorem VectorPoly.turn (hf : VectorPoly f) : VectorPoly (fun z => J (f z)) :=
  fun L => hf (L.comp J)

theorem VectorPoly.pair (hf : VectorPoly f) (hg : VectorPoly g) :
    ScalarPoly (fun z => inner ℝ (f z) (g z)) := by
  let L (i : Fin 2) : Dual ℝ Plane := (PiLp.proj 2 (fun _ : Fin 2 => ℝ) i).toLinearMap
  simp only [PiLp.inner_apply,Real.inner_apply,Fin.sum_univ_two]
  exact scalar_add (scalar_mul (hf (L 0)) (hg (L 0))) (scalar_mul (hf (L 1)) (hg (L 1)))

theorem Word.polynomial (A : Word V) (x : V) :
    VectorPoly (fun z => (A.eval z).v) ∧ ScalarPoly (fun z => (A.eval z).α x) ∧
      VectorPoly (fun z => (A.eval z).w x) := by
  induction A with
  | fixed B =>
    simp only [Word.eval]
    exact ⟨vector_const B.v,scalar_const (B.α x),vector_const (B.w x)⟩
  | join A B ha hb =>
    simp only [Word.eval,Segment.mul_v,Segment.mul_w,Segment.mul_α]
    exact ⟨ha.1.add hb.1,scalar_add ha.2.1 hb.2.1,
      (ha.2.2.add hb.2.2).add (hb.1.turn.smul ha.2.1)⟩
  | loops m A ha =>
    simp only [Word.eval,Segment.power_v,Segment.power_α,Segment.power_w]
    have h := scalar_count m
    exact ⟨ha.1.smul h,scalar_mul h ha.2.1,
      (ha.2.2.smul h).add ((ha.1.turn.smul ha.2.1).smul (scalar_quad h))⟩

def Segment.numerator (A : Segment V) (D Z : Plane) (D' : V →ₗ[ℝ] Plane) : Dual ℝ V :=
  (innerSL ℝ (D + A.v)).toLinearMap.comp (D' + A.α.smulRight (J Z) + A.w)

theorem Segment.numerator_apply (A : Segment V) (D Z : Plane) (D' : V →ₗ[ℝ] Plane)
    (x : V) : A.numerator D Z D' x =
      inner ℝ (D + A.v) (D' x + A.α x • J Z + A.w x) := rfl

theorem Segment.numerator_one (D Z : Plane) (D' : V →ₗ[ℝ] Plane) (x : V) :
    (1 : Segment V).numerator D Z D' x = inner ℝ D (D' x) := by
  change inner ℝ (D + 0) (D' x + (0:ℝ) • J Z + 0) = _
  rw [add_zero,zero_smul,add_zero,add_zero]

theorem Word.numerator_polynomial (A : Word V) (D Z : Plane) (D' : V →ₗ[ℝ] Plane) (x : V) :
    ∃ d, Grid.Degree d (fun z => (A.eval z).numerator D Z D' x) := by
  obtain ⟨hv,ha,hw⟩ := A.polynomial x
  exact polynomial_degree (((vector_const D).add hv).pair
    (((vector_const (D' x)).add ((vector_const (J Z)).smul ha)).add hw))

end Closing
end OrbitMark
end Polygon
