import Polygon.BridgeAction
import Polygon.BridgeCoupling

/-! Geometry of the two neighboring side exits in §9. The displacement
parameter ε is in units of the bridge length scale h = √(2t). -/
noncomputable section
namespace Polygon.Hinge.Tent
open Filter Topology MeasureTheory Set Metric Real ProbabilityTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radius (Z : C(Time,E)) : Curve := ⟨fun t => ‖Z t‖,Z.continuous.norm⟩
def left (a : ℝ) (b y : Curve) := -b - a • y
def right (a : ℝ) (b y : Curve) := b - a • y
def negpart (a : ℝ) := max 0 (-a)

lemma left_dist (a : ℝ) (b y z : Curve) :
    dist (left a b y) (left a b z) ≤ |a| * dist y z := by
  rw [left,left,dist_eq_norm,sub_sub_sub_cancel_left,← smul_sub,
    norm_smul,Real.norm_eq_abs,← dist_eq_norm,dist_comm z y]

omit [NormedSpace ℝ E] in
lemma perturbation {Z : C(Time,E)} {y : Curve} {ε : ℝ}
    (hy : dist y (radius Z) ≤ ε) (u : Time) :
    y u ≤ ‖Z‖ + ε := by
  have ht := (ContinuousMap.dist_apply_le_dist (f := y) (g := radius Z) u).trans hy
  rw [Real.dist_eq] at ht
  have hz : radius Z u ≤ ‖Z‖ := Z.norm_coe_le_norm _
  linarith [(abs_le.mp ht).2]

lemma double_large {a h ε s : ℝ} {b y : Curve} {Z : C(Time,E)}
    (ha : (negpart a)^2 ≤ 1/3) (hh : 0 < h) (he : 2*negpart a*h*ε ≤ 0.05)
    (hy : dist y (radius Z) ≤ ε) (hp : ∀ u, 0 ≤ y u)
    (hl : s/h ≤ peak (left a b y)) (hr : (1-s)/h ≤ peak (right a b y)) :
    (h • b,h • Z) ∈ Large E := by
  apply double_hit ha
  obtain ⟨u,hu⟩ := (attained (left a b y)).1
  obtain ⟨v,hv⟩ := (attained (right a b y)).1
  change -b u - a * y u = _ at hu
  change b v - a * y v = _ at hv
  rw [← hu,div_le_iff₀ hh] at hl
  rw [← hv,div_le_iff₀ hh] at hr
  have h₁ := spread_ge (h • b) u v
  change h*b v - h*b u ≤ _ at h₁
  have h₂ (i) : -a * y i ≤ negpart a * (‖Z‖ + ε) :=
    (mul_le_mul_of_nonneg_right (le_max_right 0 (-a)) (hp i)).trans
      (mul_le_mul_of_nonneg_left (perturbation hy i) (le_max_left _ _))
  rw [norm_smul,Real.norm_of_nonneg hh.le]
  linarith only [hl,hr,h₁,he,mul_le_mul_of_nonneg_left (h₂ u) hh.le,
    mul_le_mul_of_nonneg_left (h₂ v) hh.le]

lemma remote_large {h ε : ℝ} {b y : Curve} {Z : C(Time,E)}
    (hh : 0 < h) (he : h*ε ≤ 0.05) (hb : b start = 0)
    (hy : dist y (radius Z) ≤ ε) (hp : ∀ u, 0 ≤ y u)
    (u : Time) (hu : 1 ≤ (h*b u)^2 + (h*y u)^2) :
    (h • b,h • Z) ∈ Large E := by
  have h₁ := spread_ge (h • b) start u
  have h₂ := spread_ge (h • b) u start
  change h*b u - h*b start ≤ _ at h₁
  change h*b start - h*b u ≤ _ at h₂
  rw [hb,mul_zero,sub_zero] at h₁
  rw [hb,mul_zero,zero_sub] at h₂
  have hx := pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr ⟨by linarith,h₁⟩) 2
  rw [sq_abs] at hx
  have hv : h * y u ≤ ‖h • Z‖ + 0.05 := by
    rw [norm_smul,Real.norm_of_nonneg hh.le]
    linarith only [he,mul_le_mul_of_nonneg_left (perturbation hy u) hh.le]
  have hz := pow_le_pow_left₀ (mul_nonneg hh.le (hp u)) hv 2
  change 0.36 ≤ spread (h • b)^2 + ‖h • Z‖^2
  linarith only [hx,hz,hu,sq_nonneg (‖h • Z‖ - 0.05),sq_nonneg (spread (h • b))]

lemma radial_coupling (Z : E) {u ε : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (he : 0 ≤ ε)
    {v w : E} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1) :
    |‖Z + ε • ((1-u) • v + u • w)‖ - ‖Z‖| ≤ ε := by
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he]
  apply mul_le_of_le_one_right he
  apply (norm_add_le _ _).trans
  rw [norm_smul,norm_smul,hv,hw,Real.norm_of_nonneg hu.1,
    Real.norm_of_nonneg (sub_nonneg.mpr hu.2)]
  linarith

end Polygon.Hinge.Tent
