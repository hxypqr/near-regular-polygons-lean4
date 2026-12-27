import Polygon.Basic

/-! Planar mixed area from the polynomial for the area of a two-body
Minkowski sum. Polarization gives additivity in the first argument by
evaluating at just two scales. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory
open scoped Pointwise

structure Figure (X : Set Plane) : Prop where
  compact : IsCompact X
  convex : Convex ℝ X
  nonempty : X.Nonempty

variable {X Y Z : Set Plane} {s : ℝ}

lemma Figure.add (h : Figure X) (k : Figure Y) : Figure (X+Y) :=
  ⟨h.compact.add k.compact,h.convex.add k.convex,h.nonempty.add k.nonempty⟩

lemma Figure.smul (h : Figure X) (s : ℝ) : Figure (s • X) :=
  ⟨h.compact.smul s,h.convex.smul s,h.nonempty.image _⟩

lemma figure_body (K : Body) : Figure K.pts := ⟨K.compact,K.convex,K.nonempty⟩

/-- Twice the mixed area. -/
def crossArea (X Y : Set Plane) :=
  volume.real (X+Y) - volume.real X - volume.real Y

/-- Classical area polynomial for compact convex sets in the plane,
including segments and singletons. -/
def AreaPolynomial : Prop := ∀ ⦃X Y : Set Plane⦄, Figure X → Figure Y → ∀ ⦃s : ℝ⦄, 0 ≤ s →
  volume.real (X + s • Y) = volume.real X + s * crossArea X Y + s^2 * volume.real Y

lemma scale_area (hs : 0 ≤ s) (X : Set Plane) :
    volume.real (s • X) = s^2 * volume.real X := by
  rw [Measure.real_def,Measure.addHaar_smul_of_nonneg volume hs,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),← Measure.real_def]
  simp [Plane]

lemma crossArea_comm (X Y : Set Plane) : crossArea X Y = crossArea Y X := by
  rw [crossArea,crossArea,add_comm X Y]
  ring

lemma crossArea_self (h : Figure X) : crossArea X X = 2 * volume.real X := by
  have he := h.convex.add_smul (zero_le_one : (0:ℝ) ≤ 1) zero_le_one
  rw [one_smul] at he
  rw [crossArea,← he,scale_area (by norm_num : (0:ℝ) ≤ 1+1)]
  ring

lemma smul_sum (s : ℝ) (X Y : Set Plane) : s • (X+Y) = s • X+s • Y := by
  ext z
  simp only [mem_smul_set,mem_add]
  constructor
  · rintro ⟨_,⟨x,hx,y,hy,rfl⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,(smul_add s x y).symm⟩
  rintro ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,rfl⟩
  exact ⟨_,⟨x,hx,y,hy,rfl⟩,smul_add s x y⟩

namespace AreaPolynomial
variable (P : AreaPolynomial)
include P

lemma mono (hx : Figure X) (hy : Figure Y) (hz : Figure Z) (h : X ⊆ Y) :
    crossArea X Z ≤ crossArea Y Z := by
  by_contra! hh
  let t := (volume.real Y + 1)/(crossArea X Z - crossArea Y Z)
  have ht : 0 < t := div_pos (add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one)
    (sub_pos.mpr hh)
  have he : volume.real (X+t • Z) ≤ volume.real (Y+t • Z) :=
    measureReal_mono (Set.add_subset_add h (Subset.refl _))
      (hy.add (hz.smul t)).compact.measure_ne_top
  rw [P hx hz ht.le,P hy hz ht.le] at he
  have hi : t*(crossArea X Z - crossArea Y Z) = volume.real Y + 1 :=
    div_mul_cancel₀ _ (sub_pos.mpr hh).ne'
  linarith only [he,hi,show 0 ≤ volume.real X from measureReal_nonneg]

lemma scale (hx : Figure X) (hy : Figure Y) (hs : 0 ≤ s) :
    crossArea (s • X) Y = s * crossArea X Y := by
  rw [crossArea_comm,crossArea_comm X Y,crossArea,P hy hx hs,scale_area hs]
  ring

private lemma double (hx : Figure X) (hy : Figure Y) :
    volume.real (X+(2:ℝ) • Y) = 2*volume.real (X+Y) - volume.real X + 2*volume.real Y := by
  rw [P hx hy (by norm_num : (0:ℝ) ≤ 2),crossArea]
  ring

lemma additive (hx : Figure X) (hy : Figure Y) (hz : Figure Z) :
    crossArea (X+Y) Z = crossArea X Z + crossArea Y Z := by
  have h₁ := P.double (hx.add hy) hz
  have h₂ := P.double (hx.add (hz.smul 2)) hy
  have h₃ := P.double hx (hy.add hz)
  have h₄ := P.double hx hz
  rw [add_right_comm X ((2:ℝ) • Z) ((2:ℝ) • Y),
    add_right_comm X ((2:ℝ) • Z) Y] at h₂
  rw [smul_sum,← add_assoc,← add_assoc X Y Z] at h₃
  unfold crossArea
  linarith only [h₁,h₂,h₃,h₄]

end AreaPolynomial
end Polygon.CornerRate
