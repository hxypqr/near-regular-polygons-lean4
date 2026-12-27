import Polygon.OrbitHexHoneycomb

/-! # From the six folded rays to the algebraic angular data -/
noncomputable section
namespace Polygon
namespace Hexagon
open Real Transfer

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma z_hex (hn : n = 6) (x : ℝ) : z n x = (1-cos (3*x))/2 := by
  subst n
  have h : π*x / wedge 6 = 3*x/2 := by
    rw [wedge]
    norm_num
    field_simp
    ring
  rw [z,s,h]
  have he := Real.cos_two_mul' (3*x/2)
  rw [show 2*(3*x/2)=3*x by ring] at he
  linarith [Real.sin_sq_add_cos_sq (3*x/2)]

omit [NeZero n] in
lemma z_start (hn : n = 6) {b : ℕ} {t : ℝ} (hc : cos t = C b) :
    z n (-t) = X b := by
  rw [z_hex hn,mul_neg,cos_neg,cos_three_mul,hc,X]
  ring

omit [NeZero n] in
lemma z_turn (hn : n = 6) (x : ℝ) : z n (wedge n + x) = z n x := by
  have hw : 3*wedge n = 2*π := by
    rw [hn,wedge]
    norm_num
    ring
  rw [z_hex hn,z_hex hn,mul_add,hw,add_comm,cos_add_two_pi]

structure Rays (D : Circuit n 3) (b : ℕ) (y : ℝ) : Prop where
  angles : ∃ t u v : ℝ, cos t = C 17 ∧ cos u = C 24 ∧ sin v = S b ∧
    alpha D.legs 0 = y-v ∧ betaRay D.legs 0 = -t ∧
    alpha D.legs 1 = wedge n+t ∧ betaRay D.legs 1 = -u ∧
    alpha D.legs 2 = wedge n+u ∧ betaRay D.legs 2 = wedge n+(y+v)

theorem Rays.fold {D : Circuit n 3} {b : ℕ} {y : ℝ} (h : Rays D b y) (hn : n = 6)
    (hc : cos (3*y) = 0) : Angles D (X 17) (X 24)
      ((1-sin (3*y)*(2*Y b-1))/2) ((1+sin (3*y)*(2*Y b-1))/2) := by
  obtain ⟨t,u,v,ht,hu,hv,h₀,h₁,h₂,h₃,h₄,h₅⟩ := h.angles
  constructor
  · rw [h₀,z_hex hn,mul_sub,cos_sub,hc,Y_angle hv]
    ring
  · rw [h₁,z_start hn ht]
  · rw [h₂,z_turn hn,z_hex hn,cos_three_mul,ht,X]
    ring
  · rw [h₃,z_start hn hu]
  · rw [h₄,z_turn hn,z_hex hn,cos_three_mul,hu,X]
    ring
  · rw [h₅,z_turn hn,z_hex hn,mul_add,cos_add,hc,Y_angle hv]
    ring

theorem Pair.of_rays (P : Pair n) (b : ℕ) (hn : n = 6)
    (h : Rays (P.rep true) b (-π/6)) (h' : Rays (P.rep false) b (π/6))
    (he : ordinary (P.rep true) = ordinary (P.rep false)) : P.Honeycomb b := by
  have h₀ : 3*(-π/6) = -(π/2) := by ring
  have h₁ : 3*(π/6) = π/2 := by ring
  have hA := h.fold hn (by rw [h₀,cos_neg,cos_pi_div_two])
  have hB := h'.fold hn (by rw [h₁,cos_pi_div_two])
  rw [h₀,sin_neg,sin_pi_div_two] at hA
  rw [h₁,sin_pi_div_two] at hB
  refine ⟨?_,?_,he⟩
  · convert hA using 1 <;> ring
  · convert hB using 1 <;> ring

end Hexagon
end Polygon
