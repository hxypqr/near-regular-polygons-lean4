import Polygon.CapacityCornerWedge
import Polygon.CapacityBesselArea

/-! Each chart is an actual sector of the polygon. Points of its
two radii belong to the frontier, and every point in the open
angular interval with positive radius belongs to the interior. -/

noncomputable section
namespace Polygon.Capacity.Corner
open Filter Set Topology Real Tangential Metric Contact

structure Fits (K : Body) (S : Bessel.Chart) : Prop where
  inside : S.cut S.ρ ⊆ interior K.pts
  closed : S.closedSector ⊆ K.pts
  left : ∀ r ∈ Icc (0:ℝ) 1, S.point r 0 ∈ frontier K.pts
  right : ∀ r ∈ Icc (0:ℝ) 1, S.point r π ∈ frontier K.pts
  arc : ∀ t ∈ Ioo 0 π, S.point 1 t ∈ interior K.pts

namespace Model
variable {n : ℕ} [NeZero n] {w v : Fin n → Plane} {b : Fin n → ℝ} {ρ : ℝ} {K : Body}
    (M : Model K w b v ρ)

include M in
lemma interior_radial (i : Fin n) {r t : ℝ} (hr : r ∈ Ioc 0 ρ)
    (ht : t ∈ Ioo 0 (π - gap w i)) : radial w v i r t ∈ interior K.pts := by
  rw [M.region_eq]
  apply strict_inside
  intro j
  by_cases h₁ : i = j
  · subst j
    rw [M.outgoing]
    exact sub_lt_self _ (mul_pos hr.1 (sin_pos_of_pos_of_lt_pi ht.1
      (lt_trans ht.2 (sub_lt_self π (M.valid i).1))))
  by_cases h₂ : i = j+1
  · rw [← sub_eq_iff_eq_add.mpr h₂,M.incoming]
    exact sub_lt_self _ (mul_pos hr.1 (sin_pos_of_pos_of_lt_pi (add_pos (M.valid i).1 ht.1)
      (by linarith [ht.2])))
  exact M.inactive i j h₁ h₂ ⟨hr.1.le,hr.2⟩ _

include M in
lemma closed_radial (i : Fin n) {r t : ℝ} (hr : r ∈ Icc 0 ρ)
    (ht : t ∈ Icc 0 (π - gap w i)) : radial w v i r t ∈ region w b := by
  intro j
  by_cases h₁ : i = j
  · subst j
    rw [M.outgoing]
    exact sub_le_self _ (mul_nonneg hr.1 (sin_nonneg_of_nonneg_of_le_pi ht.1
      (le_trans ht.2 (sub_le_self π (M.valid i).1.le))))
  by_cases h₂ : i = j+1
  · rw [← sub_eq_iff_eq_add.mpr h₂,M.incoming]
    exact sub_le_self _ (mul_nonneg hr.1 (sin_nonneg_of_nonneg_of_le_pi
      (add_nonneg (M.valid i).1.le ht.1) (by linarith [ht.2])))
  exact (M.inactive i j h₁ h₂ hr _).le

lemma point_radial (i : Fin n) (r t : ℝ) :
    (M.chart i).point r t = radial w v i (ρ*r) (t / (M.chart i).ν) := rfl

theorem fits (i : Fin n) : Fits K (M.chart i) := by
  have hν := zero_lt_one.trans_le (M.chart i).low
  have hr' : ∀ r ∈ Icc (0:ℝ) 1, ρ*r ∈ Icc (0:ℝ) ρ :=
    fun _ h => ⟨mul_nonneg M.radius.le h.1,mul_le_of_le_one_right M.radius.le h.2⟩
  have ht' : ∀ t ∈ Icc (0:ℝ) π, t / (M.chart i).ν ∈ Icc 0 (π - gap w i) :=
    fun _ h => ⟨div_nonneg h.1 hν.le, (div_le_div_of_nonneg_right h.2 hν.le).trans_eq (M.chart_angle i)⟩
  constructor
  · rintro _ ⟨_,⟨q,hq,rfl⟩,rfl⟩
    rw [(M.chart i).polar_point]
    have ht := hq.2
    rw [M.chart_angle] at ht
    exact M.interior_radial i ⟨hq.1.1,hq.1.2.le⟩ ht
  · rintro _ ⟨q,hq,rfl⟩
    rw [M.region_eq]
    exact M.closed_radial i (hr' _ hq.1) (ht' _ hq.2)
  · intro r hr
    rw [M.region_eq,M.point_radial]
    apply on_boundary (M.closed_radial i (hr' r hr) (ht' _ (left_mem_Icc.mpr pi_pos.le))) (M.unit i)
    rw [M.outgoing,zero_div,sin_zero,mul_zero,sub_zero]
  · intro r hr
    rw [M.region_eq,M.point_radial]
    apply on_boundary (M.closed_radial i (hr' r hr) (ht' _ (right_mem_Icc.mpr pi_pos.le))) (M.unit (i-1))
    rw [M.incoming,M.chart_angle,add_sub_cancel,sin_pi,mul_zero,sub_zero]
  · intro t ht
    rw [M.point_radial,mul_one]
    exact M.interior_radial i ⟨M.radius,le_rfl⟩
      ⟨div_pos ht.1 hν,(div_lt_div_of_pos_right ht.2 hν).trans_eq (M.chart_angle i)⟩

end Model
end Polygon.Capacity.Corner
