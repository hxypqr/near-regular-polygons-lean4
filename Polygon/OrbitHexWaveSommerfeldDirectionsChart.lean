import Polygon.OrbitWordParamConeExact

/-! A smooth branch of the azimuth on a neighborhood of the whole
half-plane swept by a convex sector, except for the vertex. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral OrbitMark OrbitFactor
open scoped ContDiff
variable {n J : ℕ} [NeZero n] {a b : ℝ} {S : Finset ℝ}

open Sector
variable {δ : ℝ} {x : Plane}

def branch (x : Plane) := π/2 + 2*arctan (x 1/(‖x‖-x 0))

private lemma half_turn {b : ℝ} (hb : b ∈ Ioo 0 π) :
    π/2 + 2*arctan (-cos b / (1+sin b)) = b := by
  let t := (b-π/2)/2
  have ht : t ∈ Ioo (-(π/2)) (π/2) := by
    unfold t
    constructor <;> linarith [hb.1,hb.2,pi_pos]
  have he : b = 2*t+π/2 := by unfold t;ring
  have hf : -cos b / (1+sin b) = tan t := by
    rw [he,cos_add_pi_div_two,sin_add_pi_div_two,neg_neg,sin_two_mul,cos_two_mul,
      tan_eq_sin_div_cos]
    have hc := (cos_pos_of_mem_Ioo ht).ne'
    rw [show 1+(2*cos t^2-1) = 2*cos t^2 by ring]
    field_simp
  rw [hf,arctan_tan ht.1 ht.2]
  unfold t
  ring

lemma branch_eq (hd : δ ∈ Ioo (0:ℝ) π) (hx : x ∈ Sector.cone δ) :
    branch x = azimuth x := by
  obtain ⟨hr,hb,he⟩ := azimuth_data hd hx
  have h₀ : x 0 = -(‖x‖ * sin (azimuth x)) := by
    simpa only [Sector.point,Construction.xy_zero,sqrt_sq (norm_nonneg _)] using
      (congrArg (fun p : Plane => p 0) he).symm
  have h₁ : x 1 = -(‖x‖ * cos (azimuth x)) := by
    simpa only [Sector.point,Construction.xy_one,sqrt_sq (norm_nonneg _)] using
      (congrArg (fun p : Plane => p 1) he).symm
  unfold branch
  rw [h₀,h₁,sub_neg_eq_add,show ‖x‖ + ‖x‖*sin (azimuth x) = ‖x‖*(1+sin (azimuth x))
    by ring,←mul_neg,mul_div_mul_left _ _ hr.ne']
  exact half_turn ⟨hb.1,hb.2.trans_le (sub_le_self _ hd.1.le)⟩

def polarDomain : Set Plane := {x | x 0 < ‖x‖}

lemma open_polar : IsOpen polarDomain := isOpen_lt (by fun_prop) continuous_norm

lemma branch_smooth (hx : x ∈ polarDomain) : ContDiffAt ℝ ∞ branch x := by
  have hx' : x 0 < ‖x‖ := hx
  have hn : x ≠ 0 := by
    intro he
    simp [he] at hx'
  have hh : ContDiffAt ℝ ∞ (fun p : Plane => p 1/(‖p‖-p 0)) x :=
    ContDiffAt.div (by fun_prop) ((contDiffAt_norm ℝ hn).sub (by fun_prop)) (sub_pos.mpr hx').ne'
  exact contDiffAt_const.add (contDiffAt_const.mul (Real.contDiff_arctan.contDiffAt.comp _ hh))

lemma cone_left (hx : x ∈ Sector.cone δ) : x 0 < 0 := by
  simpa [Tangential.face] using hx.1

lemma cone_polar (hx : x ∈ Sector.cone δ) : x ∈ polarDomain :=
  (cone_left hx).trans_le (norm_nonneg _)

end Polygon.Transfer.NormalForm.Sectors.Annulus

