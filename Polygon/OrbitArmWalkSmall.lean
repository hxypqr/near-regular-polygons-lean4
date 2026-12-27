import Polygon.OrbitArmCycle
import Polygon.OrbitArmInterceptRow

/-! # Physical traversal of a two-row block -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
open scoped Fin.CommRing
variable {n m : ℕ} [NeZero n] {T Z X l : ℝ} {b e : Plane} {p : List (Fin n)} {i : Fin n}

theorem Track.small (hn : 5 ≤ n) (H : Cycle n m) (hl : 0 < l)
    (t : ℕ) (ho : offset n m T Z = co n 1)
    (hz : l*bigZ n ≤ Z) (he : Z+littleZ n ≤ chordX n l)
    (a : Track b e (-1) (steep n m l) X p (1-2*(t:Fin n)) 1 1 T Z) :
    ∃ U : ℝ, offset n m U (Z+littleZ n) = co n 1 ∧
      Track b e (-1) (steep n m l) X (p ++ smallBlock m t)
        (1-2*((t+1:ℕ):Fin n)) 1 1 U (Z+littleZ n) := by
  have hm := H.length
  obtain ⟨g₁,g₂,hf⟩ := small_gates hn (by omega) hl ho hz he
  have a₁ := a.row (r:=m+1) (d:=2) (k:=3) hn (by omega) (.inr (by omega)) rfl
    (.inr ⟨rfl,by rw [Nat.add_sub_cancel,H.even];ring⟩)
    (by rw [Nat.add_sub_cancel,H.even,one_mul];exact g₁)
  rw [Nat.add_sub_cancel,H.aligned,zero_mul,add_zero,pow_succ,H.even,one_mul,mul_one] at a₁
  have a₂ := a₁.row (r:=m-1) (d:=2) (k:=1) hn (by omega) (.inr (by omega)) rfl
    (.inl ⟨rfl,by rw [H.two,one_mul]⟩)
    (by rw [H.two,one_mul];exact g₂)
  rw [H.fin_two,H.short,neg_mul_neg,one_mul,
    show Z+w n 1+w n 3 = Z+littleZ n by rw [littleZ,add_assoc]] at a₂
  refine ⟨_,hf,?_⟩
  simp only [smallBlock,← List.append_assoc,Nat.cast_ofNat,Nat.cast_succ] at a₂ ⊢
  convert a₂ using 1
  ring

end Polygon.Transfer.Shear.Core.Arms
