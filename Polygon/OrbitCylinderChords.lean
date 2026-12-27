import Polygon.OrbitCylinderShort
import Polygon.OrbitShearAtlasShort

/-! # The only short chords are the two orientations of the prescribed step -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open Real OrbitMark
variable {n : ℕ} [NeZero n]

lemma mark_eq (i : Fin n) : (i.val : ZMod n) = ZMod.finEquiv n i := by
  apply ZMod.val_injective
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  cases n with
  | zero => exact Fin.elim0 i
  | succ n => rfl

lemma chord_symmetry (hn : 5 ≤ n) (i j k : Fin n)
    (h : dist (vertex n j) (vertex n i) = dist (vertex n k) (vertex n i)) :
    k = j ∨ k = i+i-j := by
  have hs := congrArg (fun x : ℝ => x^2) h
  have hh : 3 ≤ n := by omega
  rw [Chord.pair hh,Chord.pair hh] at hs
  have hp : 0 < sin (π/n) := Unfolding.sin_pos hh
  have ht : 2*((2*sin (π/n))⁻¹)^2 ≠ 0 := by positivity
  have hc := sub_right_inj.mp (mul_left_cancel₀ ht hs)
  obtain ⟨b,hb⟩ := Real.cos_eq_cos_iff.mp hc
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rcases hb with h₁|h₂
  · have ht : (k.val:ℝ)-i.val = b*n + ((j.val:ℝ)-i.val) := by
      field_simp at h₁
      linarith
    have hi : (k.val:ℤ)-i.val = b*n + ((j.val:ℤ)-i.val) := by exact_mod_cast ht
    have hm := congrArg (fun a : ℤ => (a : ZMod n)) hi
    simp only [Int.cast_sub,Int.cast_add,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      mul_zero,zero_add,mark_eq] at hm
    exact .inl ((ZMod.finEquiv n).injective (sub_left_inj.mp hm))
  · have ht : (k.val:ℝ)-i.val = b*n - ((j.val:ℝ)-i.val) := by
      field_simp at h₂
      linarith
    have hi : (k.val:ℤ)-i.val = b*n - ((j.val:ℤ)-i.val) := by exact_mod_cast ht
    have hm := congrArg (fun a : ℤ => (a : ZMod n)) hi
    simp only [Int.cast_sub,Int.cast_mul,Int.cast_natCast,ZMod.natCast_self,
      mul_zero,zero_sub,mark_eq] at hm
    right
    apply (ZMod.finEquiv n).injective
    rw [map_sub,map_add,sub_eq_iff_eq_add.mp hm]
    abel

theorem short_step (hn : 5 ≤ n) {K : Body} (hK : Regular n K) {L : Leg n}
    (ht : Trajectory K L 0) (c : Bool) (hl : L.length 0 = q n c) :
    L.word = [] ∧
      (L.finish = stop c L.start ∨ L.finish = L.start+L.start-stop c L.start) := by
  have hs := Axis.short hn c
  have hw := direct hn hK ht (hl.trans_lt hs.2)
  refine ⟨hw,chord_symmetry hn _ _ _ ?_⟩
  rw [dist_eq_norm,endpoints hn,norm_smul,axis_unit hn,Real.norm_eq_abs,abs_of_pos hs.1,mul_one]
  simpa only [Leg.length,hw,unfolded,point,map_zero,add_zero,dist_eq_norm] using hl.symm

end Polygon.Transfer.Shear.Billiard

