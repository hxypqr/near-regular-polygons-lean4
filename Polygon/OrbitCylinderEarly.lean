import Polygon.OrbitCylinderExistsLaunch

/-! # Direct chords are excluded by the small positive launch angle -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Axis Billiard
variable {n a : ℕ} [NeZero n] {K : Body} {A : Piece n → Prop}

lemma direct_bearing (hn : 5 ≤ n) {M : Leg n} (h : M.word = []) :
    bearing M = 0 ∨ π/n ≤ bearing M := by
  let i := M.start
  let k := M.finish - M.start
  have he : M.finish = i+k := by unfold i k;abel
  have hp : 0 < k.val := by
    by_contra! ht
    have hk : k = 0 := Fin.ext (by rw [Fin.val_zero];omega)
    have hh := M.nonzero
    rw [h,he,hk,add_zero,unfolded] at hh
    exact hh rfl
  have hq : 0 < Fan.C n k.val := zero_lt_one.trans_le (Fan.C_ge hn hp k.isLt)
  have ha : 0 < π/n := by positivity
  have hb : (n:ℝ)*(π/n) = π := by field_simp
  have hu := mul_le_mul_of_nonneg_right
    (show (k.val:ℝ) ≤ n by exact_mod_cast k.isLt.le) ha.le
  have hl := mul_le_mul_of_nonneg_right
    (show (1:ℝ) ≤ k.val by exact_mod_cast hp) ha.le
  rw [bearing,outgoing,h,unfolded,point_zero,point_zero,he,direct_vector hn]
  rw [launch_value hn i hq ⟨by linarith,by linarith⟩]
  by_cases hx : k.val = 1
  · left;simp [hx]
  · right
    have hm := mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ k.val by exact_mod_cast (show 2 ≤ k.val by omega)) ha.le
    linarith

lemma Label.small (L : Label n A) (hn : 5 ≤ n) (ha : 0 < a) :
    bearing (L.leg a) ∈ Set.Ioo (0:ℝ) (π/n) := by
  have he : bearing (L.leg a) = departure n L.chord (L.angleAt a) :=
    ((L.fits a ha).angles hn ha L.positive L.winding).1
  rw [he]
  have hh : L.angleAt a ∈ Set.Ioo (-(π/n)) 0 := shiftAngle_range hn ha L.positive L.chord
  unfold departure
  split <;> constructor <;> linarith [hh.1,hh.2]

end Polygon.Transfer.Shear

