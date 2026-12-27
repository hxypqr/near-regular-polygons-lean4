import Polygon.OrbitRouteGradient

/-! # Angular form of the exclusion and the terminal gradient estimate -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Real InnerProductGeometry OrbitMark
variable {r a ρ t η κ : ℝ} {d u v y : Plane}

lemma chordal (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) :
    dist d u = 2*sin (angle d u / 2) := by
  have h := sin_nonneg_of_nonneg_of_le_pi (div_nonneg (angle_nonneg d u) (by norm_num : (0:ℝ) ≤ 2))
    (by linarith [angle_le_pi d u,pi_pos])
  apply (sq_eq_sq₀ dist_nonneg (by positivity : 0 ≤ 2*sin (angle d u / 2))).mp
  rw [dist_eq_norm,norm_sub_sq_real,← cos_angle_mul_norm_mul_norm,hu,hd]
  linarith [cos_two_mul (angle d u / 2),
    sin_sq_add_cos_sq (angle d u / 2),
    congrArg cos (show 2 * (angle d u / 2) = angle d u by ring)]

lemma angular_lower (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) :
    angle d u / 2 ≤ dist d u := by
  rw [chordal hd hu]
  have hc : (1:ℝ)/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  have h := div_nonneg (angle_nonneg d u) (by norm_num : (0:ℝ) ≤ 2)
  linarith [mul_le_sin h (by linarith [angle_le_pi d u]),mul_le_mul_of_nonneg_right hc h]

lemma angular_upper (hd : ‖d‖ = 1) (hu : ‖u‖ = 1) :
    dist d u ≤ angle d u := by
  rw [chordal hd hu]
  linarith [sin_le (div_nonneg (angle_nonneg d u) (by norm_num : (0:ℝ) ≤ 2))]

variable {n : ℕ} [NeZero n] {x : space n} {i : Fin n} {B : ℝ}

theorem of_angles (hr : 0 < r) (hd : ‖d‖ = 1)
    (h : ∀ c ∈ centers x i B r, a/2 ≤ angle d c) :
    Avoids x i B r (a/4) d := by
  intro c hc
  linarith [h c hc,angular_lower hd (center_norm hr hc)]

theorem angular_separation (hr : 0 < r) (hρ : r ≤ ρ) (ht : 0 ≤ t)
    (ha : 0 < a) (ha' : a ≤ 1) (hd : ‖d‖ = 1) (hu : ‖u‖ = 1)
    (h : ∀ c ∈ centers x i B r, a/2 ≤ angle d c)
    (hu' : angle d u ≤ a/16) (hv : v ∈ tips x i B) :
    (ρ+t)*a/16 ≤ dist (ρ • d + t • u) v ∧
    ∀ y : Plane, dist (ρ • d + t • u) y ≤ r*a/32 →
      ∀ κ η : ℝ, 0 < κ → 0 ≤ η →
      y ≠ v ∧ κ*a/32 < ‖κ • u + η • unitDir (y-v)‖ := by
  have H := of_angles hr hd h
  have hh : dist d u ≤ a/4/4 := by linarith [angular_upper hd hu]
  constructor
  · linarith [H.clearance hr hρ ht (by linarith) hd hh hv]
  · intro y hy κ η hκ hη
    have hh' := H.phase hr hρ ht (by positivity) (by linarith) hd hh hu hv
      (y:=y) (by linarith) hκ hη
    exact ⟨hh'.1,by linarith [hh'.2]⟩

end Polygon.Transfer.Shear.Billiard.Angular
