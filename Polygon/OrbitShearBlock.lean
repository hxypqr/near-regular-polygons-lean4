import Polygon.OrbitShearJoint

/-! Geometric passages preserve the square class of length.
The invariant used below is the product of the first segment
length with the length of the whole chain. -/

noncomputable section
namespace Polygon.Transfer.Shear
open Real Unfolding OrbitMark
variable {n : ℕ} [NeZero n]

def Geometric (p q : Leg n) : Prop :=
  let s := InnerProductGeometry.angle (side q.start) (incoming p)
  let t := InnerProductGeometry.angle (side q.start) (outgoing q)
  cos (π^2 / wedge n) = cos (π*(s-t) / wedge n) ∨
  cos (π^2 / wedge n) = cos (π*(s+t) / wedge n)

def Chain : Leg n → List (Leg n) → Prop
  | _, [] => True
  | p, q::tail => p.finish = q.start ∧ Geometric p q ∧ Chain q tail

def total (p : Leg n) (tail : List (Leg n)) := p.length 0 + (tail.map (fun q => q.length 0)).sum

lemma geometric_product (hn : 5 ≤ n) {p q : Leg n} (h : Geometric p q) :
    p.length 0 * q.length 0 ∈ ground n := by
  have hm : 3 ≤ n := by omega
  have ha := Ray.of_vector hm (side_mem hm q.start) (side_unit hm q.start) (incoming_mem hm p)
  rw [incoming_norm hm] at ha
  have hb := Ray.of_vector hm (side_mem hm q.start) (side_unit hm q.start) (outgoing_mem hm q)
  rcases h with h|h
  · rw [sub_eq_add_neg] at h
    exact (ha.mul hm hb.neg).reduce hm (Angular.of_pole hn h)
  exact (ha.mul hm hb).reduce hm (Angular.of_pole hn h)

lemma length_ne (p : Leg n) : p.length 0 ≠ 0 :=
  norm_ne_zero_iff.mpr (sub_ne_zero.mpr p.nonzero)

lemma total_product (hn : 5 ≤ n) {p : Leg n} {tail : List (Leg n)} (h : Chain p tail) :
    p.length 0 * total p tail ∈ ground n := by
  have hm : 3 ≤ n := by omega
  induction tail generalizing p with
  | nil => simpa [total,sq] using length_square hm p
  | cons q tail ih =>
    obtain ⟨_,hg,ht⟩ := h
    have hh := (ground n).div_mem ((ground n).mul_mem (geometric_product hn hg) (ih ht))
      (length_square hm q)
    have hq := length_ne q
    convert! (ground n).add_mem (length_square hm p) hh using 1
    simp only [total,List.map_cons,List.sum_cons]
    field_simp

theorem total_square (hn : 5 ≤ n) {p : Leg n} {tail : List (Leg n)} (h : Chain p tail) :
    (total p tail)^2 ∈ ground n := by
  have hh := total_product hn h
  have hp := length_ne p
  convert! (ground n).div_mem ((ground n).mul_mem hh hh) (length_square (by omega) p) using 1
  field_simp

end Polygon.Transfer.Shear
