import Polygon.Contact

/-! # A single exterior continuation using nearest-point reflection -/

noncomputable section
namespace Polygon
namespace Strict.Helm
open Set Real Filter Topology Metric Contact
open scoped RealInnerProductSpace

private lemma closest_exists (K : Body) (p : Plane) :
    ∃ q ∈ K.pts, ∀ z ∈ K.pts, dist p q ≤ dist p z :=
  K.compact.exists_isMinOn K.nonempty (continuous_const.dist continuous_id).continuousOn

def closest (K : Body) (p : Plane) : Plane := (closest_exists K p).choose

open scoped Classical in
def prolong (K : Body) (f : Plane → ℝ) (p : Plane) : ℝ :=
  if p ∈ K.pts then f p else - f ((2:ℝ) • closest K p - p)

def offset (v x p : Plane) := ⟪v,p⟫ - ⟪v,x⟫

def wallPoint (v x p : Plane) := p - offset v x p • v

def mirror (v x p : Plane) := p - (2 * offset v x p) • v

variable {v x p : Plane}

lemma wallPoint_offset (hv : ‖v‖ = 1) (x p : Plane) :
    offset v x (wallPoint v x p) = 0 := by
  simp [offset,wallPoint,inner_sub_right,real_inner_smul_right,hv]

lemma mirror_offset (hv : ‖v‖ = 1) (x p : Plane) :
    offset v x (mirror v x p) = -offset v x p := by
  rw [mirror,offset,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hv]
  unfold offset
  ring

lemma mirror_involutive (hv : ‖v‖ = 1) (x : Plane) : Function.Involutive (mirror v x) := by
  intro p
  rw [mirror,mirror_offset hv,mirror]
  module

def wallEquiv (x : Plane) (hv : ‖v‖ = 1) : Plane ≃ᵢ Plane := by
  refine ⟨(mirror_involutive hv x).toPerm _,isometry_iff_dist_eq.mpr ?_⟩
  intro p q
  change dist (mirror v x p) (mirror v x q) = dist p q
  rw [dist_eq_norm,dist_eq_norm,show mirror v x p - mirror v x q =
    (p-q) - (2*⟪v,p-q⟫) • v by simp only [mirror,offset,inner_sub_right]; module]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq_real,norm_smul,hv,mul_one,Real.norm_eq_abs,sq_abs,real_inner_smul_right,
    real_inner_comm (p-q) v]
  ring

lemma mirror_center (v x : Plane) : mirror v x x = x := by simp [mirror,offset]

lemma closest_eq_wallPoint {K : Body} (hs : ∀ z ∈ K.pts, ⟪v,z⟫ ≤ ⟪v,x⟫)
    (hv : ‖v‖ = 1) (hp : 0 ≤ offset v x p) (hm : wallPoint v x p ∈ K.pts) :
    closest K p = wallPoint v x p := by
  let q := closest K p
  let w := wallPoint v x p
  have hq : q ∈ K.pts := (closest_exists K p).choose_spec.1
  have hd : dist p q ≤ dist p w := (closest_exists K p).choose_spec.2 w hm
  have ho : ⟪p-w,w-q⟫ ≥ 0 := by
    have he : ⟪v,w⟫ = ⟪v,x⟫ := sub_eq_zero.mp (wallPoint_offset hv x p)
    rw [show p-w = offset v x p • v by unfold w wallPoint; abel,real_inner_smul_left,
      inner_sub_right,he]
    exact mul_nonneg hp (sub_nonneg.mpr (hs _ hq))
  have hd' := pow_le_pow_left₀ dist_nonneg hd 2
  rw [dist_eq_norm,dist_eq_norm,show p-q = (p-w)+(w-q) by abel,norm_add_sq_real] at hd'
  have hz : ‖w-q‖^2 = 0 := by nlinarith [sq_nonneg ‖w-q‖]
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))).symm

end Strict.Helm
end Polygon
