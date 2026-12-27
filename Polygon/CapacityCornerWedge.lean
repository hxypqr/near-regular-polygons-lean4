import Polygon.CapacityCornerNormals
import Polygon.CapacityCornerSlack
import Polygon.CapacityBesselPair

/-! The two active support inequalities at a vertex are precisely
the two sine inequalities defining its inward sector. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Tangential Metric Contact

variable {n : ℕ} [NeZero n] {w v : Fin n → Plane} {b : Fin n → ℝ} {ρ : ℝ} {K : Body}

structure Model (K : Body) (w : Fin n → Plane) (b : Fin n → ℝ) (v : Fin n → Plane)
    (ρ : ℝ) : Prop where
  three : 3 ≤ n
  radius : 0 < ρ
  frame : Frame w b v
  region_eq : K.pts = region w b
  unit : ∀ i, ‖w i‖ = 1
  normal_eq : ∀ i, w i = ray 1 (angle w i)
  margin : Margin w b v ρ
  valid : ∀ i, gap w i ∈ Ioo 0 π
  high : ∀ i, exponent w i ≤ 4

def start (w : Fin n → Plane) (i : Fin n) := angle w (i-1) + gap w i + π/2

namespace Model
variable (M : Model K w b v ρ)

include M in
lemma low (i : Fin n) : 1 ≤ exponent w i :=
  (one_le_div (sub_pos.mpr (M.valid i).2)).mpr (sub_le_self _ (M.valid i).1.le)

def chart (i : Fin n) : Bessel.Chart :=
  ⟨v i,start w i,ρ,exponent w i,M.radius,M.low i,M.high i⟩

lemma chart_angle (i : Fin n) : π / (M.chart i).ν = π - gap w i := by
  change π / (π / (π - gap w i)) = _
  rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ pi_pos.ne']

def radial (w v : Fin n → Plane) (i : Fin n) (r t : ℝ) :=
  v i + r • Bessel.ray (start w i + t)

lemma ray_identity (t : ℝ) : Bessel.ray t = ray 1 t := by
  ext i
  fin_cases i <;> simp [Bessel.ray,Strict.axis,ray]

lemma eval_ray (a s : ℝ) : dot (ray 1 a) (Bessel.ray (a + π/2 + s)) = -sin s := by
  rw [ray_identity,dot_eval,ray_inner,eval,one_mul,
    show a - (a + π/2 + s) = -(s+π/2) by ring, cos_neg,cos_add_pi_div_two]

include M in
lemma outgoing (i : Fin n) (r t : ℝ) :
    dot (w i) (radial w v i r t) = b i - r * sin t := by
  rw [radial,map_add,M.frame.start,map_smul,smul_eq_mul]
  have h : dot (w i) (Bessel.ray (start w i+t)) = -sin t := by
    calc
      _ = dot (ray 1 (angle w (i-1) + gap w i)) (Bessel.ray (start w i+t)) := by
        rw [forward M.three,← M.normal_eq]
      _ = _ := eval_ray _ _
  rw [h]
  ring

include M in
lemma incoming (i : Fin n) (r t : ℝ) :
    dot (w (i-1)) (radial w v i r t) = b (i-1) - r * sin (gap w i + t) := by
  rw [radial,map_add,M.frame.prev,map_smul,smul_eq_mul]
  have h : dot (w (i-1)) (Bessel.ray (start w i+t)) = -sin (gap w i + t) := by
    rw [show start w i+t = angle w (i-1) + π/2 + (gap w i+t) by unfold start; ring]
    exact (congrArg (fun u => dot u (Bessel.ray (angle w (i-1) + π/2 + (gap w i+t))))
      (M.normal_eq (i-1))).trans (eval_ray _ _)
  rw [h]
  ring

include M in
lemma inactive (i j : Fin n) (h₁ : i ≠ j) (h₂ : i ≠ j+1) {r : ℝ} (hr : r ∈ Icc 0 ρ)
    (t : ℝ) : dot (w j) (radial w v i r t) < b j := by
  apply M.margin.slack M.unit h₁ h₂
  rw [radial,dist_eq_norm,add_sub_cancel_left,norm_smul,Bessel.ray_unit,mul_one,
    Real.norm_of_nonneg hr.1]
  exact hr.2

end Model
end Polygon.Capacity.Corner
