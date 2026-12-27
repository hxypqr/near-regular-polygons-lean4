import Polygon.OrbitHexPair

/-! # Weight ratio of the two triangular families

The denominators at vertices zero and two exchange A with B.
The common middle joint, the three length factors and the ordinary
reflection parity cancel. -/
noncomputable section
namespace Polygon
namespace Hexagon
open Real Transfer Finset Module OrbitMark OrbitFactor

variable {n : ℕ}

def s (n : ℕ) (x : ℝ) := sin (π*x / wedge n)
def z (n : ℕ) (x : ℝ) := s n x ^ 2

lemma square_identity (u v : ℝ) :
    cos (u-v) * cos (u+v) = 1-sin u ^ 2-sin v ^ 2 := by
  rw [cos_sub,cos_add,← sq_sub_sq,mul_pow,mul_pow,
    show cos u ^ 2 = 1 - sin u ^ 2 by linarith [sin_sq_add_cos_sq u],
    show cos v ^ 2 = 1 - sin v ^ 2 by linarith [sin_sq_add_cos_sq v]]
  ring

lemma joint {x y : ℝ} (hn : n = 6) (h : StrictJoint n x y) :
    diffraction n x y * (z n x + z n y - 1) =
      √(z n x) * √(z n y) / wedge n := by
  have hp : 5 ≤ n := by omega
  have hs : π^2 / wedge n = π/2+π := by
    rw [double_angle hp]
    subst n
    unfold OrbitMark.Closing.beta OrbitMark.Closing.M
    norm_num
  have he : cos (π*(x-y) / wedge n) * cos (π*(x+y) / wedge n) =
      -(z n x + z n y - 1) := by
    rw [mul_sub,mul_add,sub_div,add_div,square_identity]
    unfold z s
    ring
  have h₁ := h.same
  have h₂ := h.opposite
  rw [hs,cos_add_pi,cos_pi_div_two,neg_zero] at h₁ h₂
  have hw := (wedge_pos hp).ne'
  have hx := h₁.symm
  have hy := h₂.symm
  rw [h.formula hp, hs,sin_add_pi,cos_add_pi,sin_pi_div_two,cos_pi_div_two,
    neg_zero,zero_sub,zero_sub,show z n x + z n y - 1 =
      -(cos (π*(x-y) / wedge n) * cos (π*(x+y) / wedge n)) by rw [he,neg_neg]]
  unfold z s
  rw [sqrt_sq (StrictJoint.sine h.left).le, sqrt_sq (StrictJoint.sine h.right).le]
  field_simp

variable [NeZero n]

/-- Angular coordinates of one triangle in cyclic order 0,1,2. -/
structure Angles (C : Circuit n 3) (X Y A B : ℝ) : Prop where
  a₀ : z n (alpha C.legs 0) = A
  b₀ : z n (betaRay C.legs 0) = X
  a₁ : z n (alpha C.legs 1) = X
  b₁ : z n (betaRay C.legs 1) = Y
  a₂ : z n (alpha C.legs 2) = Y
  b₂ : z n (betaRay C.legs 2) = B

def ordinary (C : Circuit n 3) :=
  (-1:ℝ)^C.hits / (∏ i, √((C.legs i).length 0))

def weight (X Y A B : ℝ) := (X-A)*(Y-B)

variable {C C' : Circuit n 3} {X Y A B : ℝ}

set_option maxHeartbeats 800000 in
lemma Angles.calibrate (h : Angles C X Y A B) (hn : n = 6) (hab : A+B = 1) :
    C.W * weight X Y B A * (X+Y-1) =
      ordinary C * ((√A * √X / wedge n) * (√X * √Y / wedge n) * (√Y * √B / wedge n)) := by
  have h₀ := joint hn (C.strict 0)
  have h₁ := joint hn (C.strict 1)
  have h₂ := joint hn (C.strict 2)
  rw [h.a₀,h.b₀,show A+X-1 = X-B by linarith] at h₀
  rw [h.a₁,h.b₁] at h₁
  rw [h.a₂,h.b₂,show Y+B-1 = Y-A by linarith] at h₂
  rw [← h₀,← h₁,← h₂,Circuit.W,prod_div_distrib,
    show ∀ f : Fin 3 → ℝ, (∏ i, f i) = f 0 * f 1 * f 2 by intro f; simp [Fin.prod_univ_succ, mul_assoc]]
  unfold ordinary weight
  ring

theorem ratio (h : Angles C X Y A B) (h' : Angles C' X Y B A) (hn : n = 6)
    (hab : A+B = 1) (he : ordinary C = ordinary C') (hs : 1 < X+Y) :
    C.W * weight X Y B A = C'.W * weight X Y A B := by
  apply mul_right_cancel₀ (sub_pos.mpr hs).ne'
  rw [h.calibrate hn hab,h'.calibrate hn (by linarith),he]
  ring

end Hexagon
end Polygon
