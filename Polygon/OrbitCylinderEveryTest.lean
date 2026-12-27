import Polygon.OrbitCylinderInclined

/-! # Two inverse twists force every competing copy to come from a short ray -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real Axis Billiard OrbitMark Closing
variable {n m a b : ℕ} [NeZero n] {K : Body} {c : Bool}

lemma scale_turns (n a : ℕ) :
    ((2*n*a : ℕ):ℝ)*Twist.c n = scale n*a := by
  simp only [Closing.scale,Twist.c,Twist.angle]
  push_cast
  ring

theorem CutTable.untwist (H : CutTable n K) (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b)
    {j : ℤ} {s : Bool} {r : ℝ}
    (h : Projected n K (atWall n j s (shiftAngle n c a b)) r)
    (hs : r^2 = X n c b ^ 2 + outerY n c a b ^ 2) :
    Projected n K (j*(π/n)) (q n c) := by
  obtain ⟨v,p,hv,hp⟩ := H.down h (2*n*a)
  let i : ℤ := if c then 2 else -1
  have hi : i*(π/n) = tilt n c := by cases c <;> norm_num [i,tilt,Twist.angle]
  obtain ⟨w,l,hw,hl⟩ := H.inclined hp (2*n*b) i
  rw [scale_turns] at hv
  rw [scale_turns,hi] at hw
  obtain ⟨rfl,rfl⟩ := Across.undo hn ha hb h.pos hs hv hw
  cases s <;> simpa [atWall,oriented] using hl

variable {A : Piece n → Prop}

theorem Label.short_test (H : CutTable n K) (hn : 5 ≤ n) (hK : Regular n K)
    (L : Label n A) (ha : 0 < a) {M : Leg n} (hm : Trajectory K M 0)
    (hl : M.length 0 = L.len a)
    (hh : ∃ k : Fin (n+1), bearing M = k.val * (π/n) + L.angleAt a ∨
      bearing M = k.val * (π/n) - L.angleAt a) : L.FromShort K a M := by
  obtain ⟨j,s,hj⟩ := cell_of_bearing hn hK hm (shiftAngle_range hn ha L.positive L.chord) hh
  rw [cell_split] at hj
  let k : ℤ := ↑(if s then j.val + 1 else j.val)
  have he : k*(π/n) = cellWall (n:=n) j s := by simp [k,cellWall]
  have h : Projected n K (atWall n k s (L.angleAt a)) (L.len a) := by
    rw [atWall,he,Label.angleAt,← hj]
    exact .inr ⟨M,hm,hl,rfl⟩
  have hu := H.untwist hn ha L.positive h ((L.fits _ ha).square hn L.winding)
  rw [he] at hu
  refine ⟨_,hu.base hn hK (wall_range hn j s),?_⟩
  rw [hj]
  cases s
  · right
    rw [sub_eq_add_neg]
    rfl
  · exact .inl rfl

namespace Core.Layout
variable (T : Layout n m) (h₅ : 5 ≤ n) (h₆ : n ≠ 6)

theorem every_test (H : CutTable n K) (hK : Regular n K) (i : Fin m)
    (ha : 0 < a) (hi : (T.sample h₅ h₆ i).isolated a)
    {M : Leg n} (hm : M ∈ T.candidates h₅ h₆ K i a) :
    (T.sample h₅ h₆ i).FromShort K a M :=
  (T.sample h₅ h₆ i).short_test H h₅ hK ha hm.1
    (T.copy_length h₅ h₆ i ha hm.2) (T.copy_angles h₅ h₆ i ha hi hm.2)

end Core.Layout
end Polygon.Transfer.Shear
