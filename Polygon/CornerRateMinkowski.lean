import Polygon.CornerRateTerminal
import Polygon.CornerRatePose
import Polygon.CornerRateNormalDisk

/-! The planar mixed-area inequality and its equality case, proved
by the relative inradius argument. No Brunn–Minkowski input. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {X H : Set Plane} {a b c t : ℝ}

lemma discriminant_bound (hb : 0 < b) (h : a - t*c + t^2*b ≤ 0) :
    4*a*b ≤ c^2 := by
  linarith only [sq_nonneg (c - 2*t*b),mul_nonpos_of_nonpos_of_nonneg h hb.le]

lemma discriminant_equal (hb : 0 < b) (h : a - t*c + t^2*b ≤ 0)
    (he : c^2 = 4*a*b) : t^2*b = a := by
  have hn : (c - 2*t*b)^2 ≤ 0 := by
    linarith only [mul_nonpos_of_nonpos_of_nonneg h hb.le,he]
  have hc : c = 2*t*b := sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hn (sq_nonneg _)))
  rw [hc] at he
  apply mul_right_cancel₀ hb.ne'
  linarith only [he]

namespace MeasureLaw
variable (P : MeasureLaw)
include P

theorem inradius (K : Body) (hH : Figure H) (hp : 0 < volume.real H) :
    ∃ ρ > 0, ∃ v : Plane, (fun y => y+v) '' (ρ • H) ⊆ K.pts ∧
      area K - ρ * crossArea K.pts H + ρ^2 * volume.real H ≤ 0 := by
  obtain ⟨y,hy⟩ := hH.nonempty
  let Y := (fun x => x + -y) '' H
  have h0 : (0:Plane) ∈ Y := ⟨_,hy,add_neg_cancel y⟩
  have hp' : 0 < volume.real Y := (shift_area H (-y)).symm ▸ hp
  obtain ⟨ρ,hr,⟨w,hw⟩,h⟩ := P.terminal K (hH.shift (-y)) h0 hp'
  rw [cross_shift,shift_area] at h
  refine ⟨ρ,hr,w + ρ • (-y),?_,h⟩
  rintro _ ⟨z,hz,rfl⟩
  obtain ⟨u,hu,rfl⟩ := Set.mem_smul_set.mp hz
  have hn := hw (u + -y) ⟨u,hu,rfl⟩
  rw [smul_add,add_left_comm] at hn
  exact hn

theorem inequality (hx : Figure X) (hh : Figure H) :
    4 * volume.real X * volume.real H ≤ crossArea X H ^ 2 := by
  by_cases hi : (interior X).Nonempty
  · rcases (show 0 ≤ volume.real H from measureReal_nonneg).eq_or_lt with h|h
    · rw [← h,mul_zero]
      exact sq_nonneg _
    let K : Body := ⟨X,hx.compact,hx.convex,hi⟩
    obtain ⟨ρ,_,_,_,hu⟩ := P.inradius K hh h
    exact discriminant_bound h hu
  rw [empty_interior_area hx.convex hi,mul_zero,zero_mul]
  exact sq_nonneg _

theorem equality : MixedEquality := by
  intro K Q he
  obtain ⟨ρ,hr,v,hsub,hu⟩ := P.inradius K (figure_body Q) (area_pos Q)
  have hv : volume.real ((fun y => y+v) '' (ρ • Q.pts)) = area K := by
    rw [shift_area,scale_area hr.le]
    exact discriminant_equal (area_pos Q) hu he
  have h := area_rigid (((figure_body Q).smul ρ).shift v).compact hsub hv
  refine ⟨ρ,hr,-v,?_⟩
  rw [← h,image_image]
  simp only [show (fun x : Plane => -v+(x+v)) = id from funext fun _ => by dsimp; abel,image_id]

end MeasureLaw

def MeasureLaw.planar (P : MeasureLaw) : PlanarLaw where
  measure := P.measure
  total := P.total
  minkowski := fun _ _ hx hy => P.inequality hx hy

end Polygon.CornerRate
