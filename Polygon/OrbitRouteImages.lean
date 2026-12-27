import Polygon.OrbitWordParamConeCircles

/-! # The five possible direct images of an obtuse sector

The classification is by the actual Sommerfeld index. Both grazing
endpoints are included. The alternatives are the unreflected point,
one reflection in either line, or two reflections in either order. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Set Real CornerRate CornerRate.Sector
variable {δ : ℝ} {x y : Plane} {e : Bool} {j : ℤ}

lemma obtuse_closed (hd : δ ∈ Ioo 0 (π/2))
    (hx : azimuth x ∈ Icc 0 (π-δ))
    (hy : azimuth y ∈ Icc 0 (π-δ)) (h : |angleAt (physicalRays δ x y e) j| ≤ π) :
    (e = false ∧ (j = 0 ∨ j = 1 ∨ j = -1)) ∨
      (e = true ∧ (j = 0 ∨ j = -1)) := by
  have hd' : δ ∈ Ioo 0 π := ⟨hd.1,by linarith [hd.2,pi_pos]⟩
  obtain ⟨hx₁,hx₂⟩ := hx
  obtain ⟨hy₁,hy₂⟩ := hy
  have hp : 0 < π-δ := sub_pos.mpr hd'.2
  have hlo (hj : j ≤ -2) : 2*(j:ℝ)*(π-δ) ≤ -4*(π-δ) :=
    mul_le_mul_of_nonneg_right (by linarith [show (j:ℝ) ≤ -2 by exact_mod_cast hj]) hp.le
  have hhi (hj : 2 ≤ j) : 4*(π-δ) ≤ 2*(j:ℝ)*(π-δ) :=
    mul_le_mul_of_nonneg_right (by linarith [show (2:ℝ) ≤ j by exact_mod_cast hj]) hp.le
  cases e with
  | false =>
    left
    refine ⟨rfl,?_⟩
    simp only [angleAt,physicalRays,signedAngle,Bool.false_eq_true,if_false,abs_le] at h
    have hl : ¬ j ≤ -2 := by intro hj;linarith [hlo hj,hd.2,pi_pos]
    have hu : ¬ 2 ≤ j := by intro hj;linarith [hhi hj,hd.2,pi_pos]
    omega
  | true =>
    right
    refine ⟨rfl,?_⟩
    simp only [angleAt,physicalRays,signedAngle,if_true,abs_le] at h
    have hl : ¬ j ≤ -2 := by intro hj;linarith [hlo hj,hd.2,pi_pos]
    have hu : ¬ 1 ≤ j := by
      intro hj
      have he : 2*(π-δ) ≤ 2*(j:ℝ)*(π-δ) :=
        mul_le_mul_of_nonneg_right (by linarith [show (1:ℝ) ≤ j by exact_mod_cast hj]) hp.le
      linarith [hd.2]
    omega

lemma obtuse_indices (hd : δ ∈ Ioo 0 (π/2)) (hx : x ∈ Sector.cone δ)
    (hy : y ∈ Sector.cone δ) (h : |angleAt (physicalRays δ x y e) j| ≤ π) :
    (e = false ∧ (j = 0 ∨ j = 1 ∨ j = -1)) ∨
      (e = true ∧ (j = 0 ∨ j = -1)) := by
  have hd' : δ ∈ Ioo 0 π := ⟨hd.1,by linarith [hd.2,pi_pos]⟩
  exact obtuse_closed hd (Ioo_subset_Icc_self (azimuth_data hd' hx).2.1)
    (Ioo_subset_Icc_self (azimuth_data hd' hy).2.1) h

/-- Ordered list acting on the source, with the outer reflection first. -/
def imageWord {n : ℕ} [NeZero n] (i : Fin n) (e : Bool) (j : ℤ) : List (Fin n) :=
  if e then if j = 0 then [i] else [i+1]
  else if j = 0 then [] else if j = 1 then [i+1,i] else [i,i+1]

lemma imageWord_length {n : ℕ} [NeZero n] (i : Fin n) (e : Bool) (j : ℤ) :
    (imageWord i e j).length ≤ 2 := by
  unfold imageWord
  split_ifs <;> simp

end Polygon.Transfer.NormalForm.Cone.Slab
