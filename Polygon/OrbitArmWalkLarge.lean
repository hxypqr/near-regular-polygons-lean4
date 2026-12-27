import Polygon.OrbitArmCycle
import Polygon.OrbitArmInterceptRow

/-! # Physical traversal of all four rows, including a collapsed third row -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
open scoped Fin.CommRing
variable {n m : ℕ} [NeZero n] {T Z X l : ℝ} {b e : Plane} {p : List (Fin n)} {i : Fin n}

theorem Track.large (hn : 5 ≤ n) (H : Cycle n m) (hl : 0 < l)
    (t : ℕ) (ho : offset n m T Z = co n 1)
    (hz : 0 ≤ Z) (he : Z+bigZ n ≤ l*bigZ n)
    (a : Track b e (-1) (steep n m l) X p (1-6*(t:Fin n)) 1 1 T Z) :
    ∃ U : ℝ, offset n m U (Z+bigZ n) = co n 1 ∧
      Track b e (-1) (steep n m l) X (p ++ largeBlock m t)
        (1-6*((t+1:ℕ):Fin n)) 1 1 U (Z+bigZ n) := by
  have hm := H.length
  obtain ⟨g₁,g₂,g₃,g₄,hf⟩ := large_gates hn (by omega) hl ho hz he
  let i : Fin n := 1-6*(t:Fin n)
  change Track _ _ _ _ _ _ i _ _ _ _ at a
  have a₁ := a.row (r:=m-1) (d:=2) (k:=3) hn (by omega) (.inr (by omega)) rfl
    (.inr ⟨rfl,by rw [H.two];ring⟩) (by rw [H.two,one_mul];exact g₁)
  rw [H.fin_two,H.short,mul_one,Nat.cast_one,mul_one,Nat.cast_ofNat,
    show i + -2 + 2 = i by ring] at a₁
  have a₂ := a₁.row (r:=m) (d:=4) (k:=5) hn (by omega) (.inr (by omega)) rfl
    (.inr ⟨rfl,by rw [H.short];ring⟩)
    (by rw [H.short,neg_mul_neg,one_mul];exact g₂)
  rw [H.fin_short,H.even,one_mul,Nat.cast_ofNat,Nat.cast_ofNat,
    show i + -1*3 + 4 = i+1 by ring] at a₂
  let r := if n = 5 then 1 else m-1
  have hr : 0 < r := by unfold r;split <;> omega
  have hr' : r = 1 ∨ 1 ≤ 5 ∧ 5 < n := by unfold r;split <;> omega
  obtain ⟨hr₁,hr₂,hr₃⟩ := H.five
  have a₃ := a₂.row (r:=r) (d:=4) (k:=3) hn hr hr' rfl
    (.inl ⟨rfl,by rw [hr₂,one_mul]⟩)
    (by rw [hr₂,one_mul];exact g₃)
  rw [hr₁,neg_mul_neg,one_mul,Nat.cast_ofNat,Nat.cast_ofNat,hr₃,
    show i+1 + -10 + 4 = i-5 by ring] at a₃
  have a₄ := a₃.row (r:=m) (d:=2) (k:=1) hn (by omega) (.inr (by omega)) rfl
    (.inl ⟨rfl,by rw [H.short,mul_one]⟩)
    (by rw [H.short,mul_one];exact g₄)
  rw [H.fin_short,H.even,one_mul,
    show Z+w n 1+w n 3+w n 5+w n 3 = Z+bigZ n by unfold bigZ;ring] at a₄
  refine ⟨_,hf,?_⟩
  simp only [largeBlock,← List.append_assoc,Nat.cast_ofNat,Nat.cast_succ,i] at a₄ ⊢
  convert a₄ using 1
  ring

end Polygon.Transfer.Shear.Core.Arms
