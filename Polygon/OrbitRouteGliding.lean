import Polygon.OrbitRouteChains
import Polygon.OrbitArmInterceptRoutes

/-! # No direct or gliding segment in a critical closed path

A direct chord forms an integral multiple of the basic angle with the
starting side. The isolated copy class of a sheared arm has a strictly
intermediate angular offset. This also excludes paths running along
seams, even though those were not required to enter the interior. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark OrbitMark.Closing Axis Billiard
variable {n m r : ℕ} [NeZero n] {K : Body}

lemma direct_index (hn : 5 ≤ n) {M : Leg n} (h : M.word = []) :
    ∃ j : ℤ, bearing M = j * (π/n) := by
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
  refine ⟨(k.val:ℤ)-1,?_⟩
  rw [bearing,outgoing,h,unfolded,point_zero,point_zero,he,direct_vector hn]
  rw [launch_value hn i hq ⟨by linarith,by linarith⟩]
  push_cast
  ring

lemma no_shift {u v : ℝ} (h : u ∈ Set.Ioo (-v) 0) (k : ℤ) : u ≠ k * v := by
  obtain ⟨h₁,h₂⟩ := h
  have hv : 0 < v := by linarith
  intro he
  by_cases hk : 0 ≤ k
  · exact h₂.not_ge (he.symm ▸ mul_nonneg (show (0:ℝ) ≤ k by exact_mod_cast hk) hv.le)
  have hu : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
  linarith [mul_le_mul_of_nonneg_right hu hv.le]

namespace Core.Arms
variable {W : Bool → Word ↥(space n)}
  (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hK : Regular n K)
  (H : ∀ c, Arms.Realized c (W c)) (T : Layout n m)

lemma copy_not_direct (i : Fin m) {a : ℕ} (ha : 0 < a)
    {M : Leg n} (hc : (labels h₅ h₆ hK H T i).copies a M)
    (hl : M.length 0 = (labels h₅ h₆ hK H T i).len a) : M.word ≠ [] := by
  intro hw
  let D := labels h₅ h₆ hK H T i
  have hh : (canonical h₅).edgePictures.copies (T.target i) (2*n*a) M := hc
  have hd := (D.fits _ ha).square h₅ D.winding
  have hp := (D.root h₅ a).1
  have hx := (signed_coords h₅ ha D.positive hp hd).1
  have hu : (T.target i).x = dx (D.angleAt a) (D.len a) := (T.matched i).1.trans hx
  have hsingle : SingleCopy ((canonical h₅).edgePictures.copies (T.target i) (2*n*a))
      (Piece.single M) := ⟨rfl,hh⟩
  obtain ⟨k,hk⟩ := (Atlas.isolated_bearing (D:=canonical h₅) (a:=2*n*a) hp ((Piece.single_len M).trans hl) hu hsingle).2
  obtain ⟨j,hj⟩ := direct_index h₅ hw
  have ht : D.angleAt a ∈ Set.Ioo (-(π/n)) 0 := shiftAngle_range h₅ ha D.positive D.chord
  change bearing M = _ ∨ bearing M = _ at hk
  rcases hk with hk|hk
  · apply no_shift ht (j-k)
    rw [Int.cast_sub,sub_mul]
    linarith
  · apply no_shift ht (k-j)
    rw [Int.cast_sub,sub_mul]
    linarith

theorem no_gliding (S : Selection n (canonical h₅).available (Fin m))
    (hf : S.F = labels h₅ h₆ hK H T) (p : Fin r → Piece n)
    (hp : ∀ j, ∀ M ∈ (p j).start :: (p j).rest, PhysicalLeg K M 0)
    (hs : ∑ i, S.length i = ∑ j, (p j).len) (hc : r ≤ m) :
    r = m ∧ (∀ j, (p j).rest = []) ∧
      ∀ j, ∀ M ∈ (p j).start :: (p j).rest, Trajectory K M 0 := by
  obtain ⟨he,hr,⟨f,hf',_⟩,_⟩ := S.forced h₅ p (fun j =>
    physical_piece h₅ hK (P:=p j) (fun q hq => hp j q hq)) hs (by simpa using hc)
  refine ⟨by simpa using he,hr,?_⟩
  intro j M hM
  obtain ⟨i,rfl⟩ := f.surjective j
  simp only [hr,List.mem_singleton] at hM
  subst M
  have hl := (hf' i).1
  have hu := (hf' i).2
  rw [Selection.copy,hf] at hu
  rw [Selection.length,Selection.leg,hf,Piece.len,total,hr,List.map_nil,List.sum_nil,add_zero] at hl
  exact (hp _ _ (List.mem_cons_self ..)).resolve_left
    (copy_not_direct h₅ h₆ hK H T i (S.pos i) hu hl)

end Core.Arms
end Polygon.Transfer.Shear
