import Polygon.OrbitWordAngle

/-! # Closed reflection words and the signed sum over sheets

All lengths and directions here are evaluated on the marked polygon.
Reversing the preceding word gives the outward incoming ray at the
current vertex. -/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset OrbitMark

variable {n r : ℕ} [NeZero n] [NeZero r]

def outgoing (p : Leg n) : Plane := unfolded p.finish p.word 0 - point p.start 0

def incoming (p : Leg n) : Plane := unfolded p.start p.word.reverse 0 - point p.finish 0

def alpha (w : Fin r → Leg n) (j : Fin r) :=
  InnerProductGeometry.angle (side (w j).start) (incoming (w (j-1)))

def betaRay (w : Fin r → Leg n) (j : Fin r) :=
  InnerProductGeometry.angle (side (w j).start) (outgoing (w j))

structure Circuit (n r : ℕ) [NeZero n] [NeZero r] where
  legs : Fin r → Leg n
  joins : ∀ i, (legs (i-1)).finish = (legs i).start
  strict : ∀ i, StrictJoint n (alpha legs i) (betaRay legs i)

namespace Circuit
variable (C : Circuit n r)

def hits := ∑ i, (C.legs i).word.length

def W : ℝ := (-1:ℝ)^C.hits *
  ∏ i, diffraction n (alpha C.legs i) (betaRay C.legs i) / √((C.legs i).length 0)

lemma length_pos (i : Fin r) : 0 < (C.legs i).length 0 :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (C.legs i).nonzero)

theorem W_ne (hn : 5 ≤ n) : C.W ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (prod_ne_zero_iff.mpr fun i _ =>
    div_ne_zero ((C.strict i).nonzero hn) (Real.sqrt_pos.mpr (C.length_pos i)).ne')

def angle (i : Fin r) (b : Bool) :=
  if b then alpha C.legs i + betaRay C.legs i else alpha C.legs i - betaRay C.legs i

def lift (η : Fin r → Bool) :=
  (-1:ℝ)^(C.hits + ∑ i, (η i).toNat) *
    ∏ i, cone n (C.angle i (η i)) / √((C.legs i).length 0)

theorem sheet_sum : (∑ η, C.lift η) = C.W := by
  let F (i : Fin r) (b : Bool) :=
    (-1:ℝ)^b.toNat * (cone n (C.angle i b) / √((C.legs i).length 0))
  have ht (i : Fin r) : (∑ b, F i b) =
      diffraction n (alpha C.legs i) (betaRay C.legs i) / √((C.legs i).length 0) := by
    rw [Fintype.sum_bool]
    simp only [F,angle,if_true,Bool.false_eq_true,if_false,Bool.toNat_true,Bool.toNat_false,
      pow_zero,pow_one,diffraction]
    ring
  have he (η : Fin r → Bool) : C.lift η = (-1:ℝ)^C.hits * ∏ i, F i (η i) := by
    simp only [lift,F,prod_mul_distrib,prod_pow_eq_pow_sum,pow_add,mul_assoc]
  simp_rw [he]
  rw [← mul_sum,← Fintype.prod_sum (κ := fun _ : Fin r => Bool) F]
  simp_rw [ht]
  rfl

end Circuit
end Transfer
end Polygon
