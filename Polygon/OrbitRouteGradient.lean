import Polygon.OrbitRouteAvoidance

/-! # The outgoing angular complement has no stationary terminal pairing

The packet center stays away from every admissible developed tip even
after extending the propagation by the terminal radius. This gives a
lower bound on the gradient of the sum of the phases at all terminal
points in a narrow packet. Neither the terminal frequency nor the
length of the intervening flight enters the constant. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Real Set OrbitMark

variable {r a s ρ t η κ : ℝ} {u d v g y : Plane}

lemma frequency_gap (hu : ‖u‖ = 1) (hg : ‖g‖ = 1) (hκ : 0 < κ) (hη : 0 ≤ η) :
    κ * ‖u + g‖ ≤ 2 * ‖κ • u + η • g‖ := by
  have he := abs_norm_sub_norm_le (κ • u) (-(η • g))
  rw [norm_neg,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_pos hκ,abs_of_nonneg hη,hu,hg,mul_one,mul_one,sub_neg_eq_add] at he
  have ht := norm_add_le (κ • u + η • g) ((κ-η) • g)
  rw [show κ • u + η • g + (κ-η) • g = κ • (u+g) by module,
    norm_smul,Real.norm_eq_abs,abs_of_pos hκ,norm_smul,Real.norm_eq_abs,hg,mul_one] at ht
  linarith

lemma terminal_error (hs : 0 ≤ s) (hv : y - s • g = v) :
    dist (ρ • d + (t+s) • u) v ≤ dist (ρ • d + t • u) y + s*‖u + g‖ := by
  rw [dist_eq_norm,dist_eq_norm,← hv,
    show ρ • d + (t+s) • u - (y - s • g) = (ρ • d + t • u - y) + s • (u+g) by module]
  simpa only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hs] using
    norm_add_le (ρ • d + t • u - y) (s • (u+g))

variable {n : ℕ} [NeZero n] {x : space n} {i : Fin n} {B : ℝ}

theorem Avoids.terminal (h : Avoids x i B r a d) (hr : 0 < r)
    (hρ : r ≤ ρ) (ht : 0 ≤ t) (ha : 0 < a) (ha' : a ≤ 1) (hd : ‖d‖ = 1)
    (hu : dist d u ≤ a/4) (hu' : ‖u‖ = 1) (hv : v ∈ tips x i B)
    (hy : dist (ρ • d + t • u) y ≤ r*a/8)
    (hs : 0 ≤ s) (he : y - s • g = v) (hg : ‖g‖ = 1)
    (hκ : 0 < κ) (hη : 0 ≤ η) :
    κ*a/8 < ‖κ • u + η • g‖ := by
  have hc := h.clearance hr hρ (add_nonneg ht hs) ha' hd hu hv
  have hangle : a/4 < ‖u + g‖ := by
    by_contra! h'
    linarith [terminal_error (ρ:=ρ) (d:=d) (u:=u) (t:=t) hs he,
      mul_le_mul_of_nonneg_left h' hs,mul_le_mul_of_nonneg_right hρ ha.le,
      mul_nonneg ht ha.le,mul_pos hr ha]
  linarith [frequency_gap hu' hg hκ hη,mul_lt_mul_of_pos_left hangle hκ]

theorem Avoids.phase (h : Avoids x i B r a d) (hr : 0 < r)
    (hρ : r ≤ ρ) (ht : 0 ≤ t) (ha : 0 < a) (ha' : a ≤ 1) (hd : ‖d‖ = 1)
    (hu : dist d u ≤ a/4) (hu' : ‖u‖ = 1) (hv : v ∈ tips x i B)
    (hy : dist (ρ • d + t • u) y ≤ r*a/8)
    (hκ : 0 < κ) (hη : 0 ≤ η) :
    y ≠ v ∧ κ*a/8 < ‖κ • u + η • unitDir (y-v)‖ := by
  have hne : y ≠ v := by
    rintro rfl
    linarith [h.clearance hr hρ ht ha' hd hu hv,
      mul_le_mul_of_nonneg_right hρ ha.le,mul_nonneg ht ha.le,mul_pos hr ha]
  refine ⟨hne,h.terminal hr hρ ht ha ha' hd hu hu' hv hy (norm_nonneg (y-v)) ?_
    (unit_norm (sub_ne_zero.mpr hne)) hκ hη⟩
  rw [radial,sub_sub_cancel]

end Polygon.Transfer.Shear.Billiard.Angular
