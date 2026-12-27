import Polygon.OrbitRouteTravel
import Polygon.OrbitSpatialMovingBox

/-! # Direction lists in the actual moving polar frames

Use every chart label, including tips that coincide. No minimum
spacing of the directions, or lower bound on a developed length,
is required. The coordinate is the azimuth used by the wave kernel. -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard.Angular
open Real Set OrbitMark InnerProductGeometry CornerRate CornerRate.Construction
open NormalForm.Sectors Hexagon.Packet.Spectral Tail.Fan
variable {n : ℕ} [NeZero n] {x : space n} {i : Fin n} {u v : Plane} {a B r : ℝ}

lemma azimuth_angle (v : Plane) : Sector.azimuth v = angle v (xy 0 (-1)) := by
  have h₁ : ‖xy 0 (-1)‖ = 1 := by simp [xy,Construction.basis]
  rw [Sector.azimuth,InnerProductGeometry.angle,xy_inner,h₁]
  simp

lemma azimuth_diff (u v : Plane) :
    |Sector.azimuth u - Sector.azimuth v| ≤ angle u v := by
  rw [azimuth_angle,azimuth_angle]
  have h₁ := angle_le_angle_add_angle u v (xy 0 (-1))
  have h₂ := angle_le_angle_add_angle v u (xy 0 (-1))
  rw [angle_comm v u] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def bearing (x : space n) (i : Fin n) (y : Plane) := Sector.azimuth (centerFrame x i y)

lemma bearing_diff (x : space n) (i : Fin n) (u v : Plane) :
    |bearing x i u - bearing x i v| ≤ angle (u - point (i+1) x) (v - point (i+1) x) := by
  have he := azimuth_diff (centerFrame x i u) (centerFrame x i v)
  rw [centerFrame,Region.polarFrame,Region.polarFrame,LinearIsometry.angle_map] at he
  exact he

def bearings (x : space n) (i : Fin n) (B : ℝ) : Finset ℝ := by
  classical
  exact (charts_finite n B).toFinset.image fun c =>
    bearing x i (Path.iso x c.2 (point c.1 x))

theorem bearings_card (x : space n) (i : Fin n) (B : ℝ) :
    (bearings x i B).card ≤ (charts n B).ncard := by
  classical
  exact Finset.card_image_le.trans_eq (Set.ncard_eq_toFinset_card _ (charts_finite n B)).symm

def Outside (x : space n) (i : Fin n) (B a : ℝ) (u : Plane) :=
  ∀ b ∈ bearings x i B, a ≤ |bearing x i u-b|

theorem Outside.separated (H : Outside x i B a u) (hr : 0 < r)
    (hu : u ≠ point (i+1) x) :
    ∀ c ∈ centers x (i+1) B r, a ≤ angle (unitDir (u - point (i+1) x)) c := by
  classical
  rintro c ⟨v,⟨⟨d,hd,rfl⟩,hv⟩,rfl⟩
  have h₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have h₁ := (half_pos hr).trans_le hv
  rw [unitDir,unitDir,angle_smul_left_of_pos _ _ (inv_pos.mpr h₀),
    angle_smul_right_of_pos _ _ (inv_pos.mpr h₁)]
  refine le_trans (H _ ?_) (bearing_diff x i u (Path.iso x d.2 (point d.1 x)))
  exact Finset.mem_image.mpr ⟨d,(charts_finite n B).mem_toFinset.mpr hd,rfl⟩

lemma bearing_lipschitz (x : space n) (i : Fin n)
    (hu : u ≠ point (i+1) x) (hv : v ≠ point (i+1) x) :
    dist u (point (i+1) x) * |bearing x i u - bearing x i v| ≤ 4*dist u v := by
  let y := u - point (i+1) x
  let z := v - point (i+1) x
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu)
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv)
  have ht := angular_lower (unit_norm (norm_pos_iff.mp hy)) (unit_norm (norm_pos_iff.mp hz))
  have hh := radial_error hy (unit_norm (norm_pos_iff.mp hy)) (norm_pos_iff.mp hz)
  rw [radial] at hh
  rw [unitDir,unitDir,angle_smul_left_of_pos _ _ (inv_pos.mpr hy),
    angle_smul_right_of_pos _ _ (inv_pos.mpr hz)] at ht
  have hl : |bearing x i u - bearing x i v| ≤ 2 * dist (unitDir y) (unitDir z) := by
    have h : |bearing x i u - bearing x i v| ≤ angle y z := bearing_diff x i u v
    unfold unitDir
    linarith
  rw [dist_eq_norm]
  have he : dist y z = dist u v := dist_sub_right _ _ _
  rw [he] at hh
  exact (mul_le_mul_of_nonneg_left hl hy.le).trans (by change ‖y‖ * _ ≤ _; linarith)

theorem Outside.move (H : Outside x i B a u) (hr : 0 < r)
    (hρ : r ≤ dist u (point (i+1) x)) (ha : a ≤ 1) (hc : dist u v ≤ r*a/8) :
    r/2 ≤ dist v (point (i+1) x) ∧ Outside x i B (a/2) v := by
  have hv : r/2 ≤ dist v (point (i+1) x) := by
    linarith [dist_triangle u v (point (i+1) x),mul_le_mul_of_nonneg_left ha hr.le]
  have hu := dist_pos.mp (hr.trans_le hρ)
  have he := dist_pos.mp ((half_pos hr).trans_le hv)
  have ht := (mul_le_mul_of_nonneg_right hρ (abs_nonneg _)).trans (bearing_lipschitz x i hu he)
  have hd : |bearing x i u-bearing x i v| ≤ a/2 := by
    apply le_of_mul_le_mul_left _ hr
    linarith
  refine ⟨hv,fun b hb => ?_⟩
  have hy := H b hb
  linarith [abs_sub_le (bearing x i u) (bearing x i v) b]

end Polygon.Transfer.Shear.Billiard.Angular
