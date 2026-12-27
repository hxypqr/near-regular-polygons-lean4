import Polygon.OrbitArmPairs
import Polygon.OrbitArmInsert
import Polygon.OrbitArmInterceptEnds

/-! # Two outer loop powers per short chord block -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

lemma head_chord (hn : 5 ≤ n) : Centered (axis true (0:Fin n)) [] (1:Fin n) 1 := by
  change center (1:Fin n) 1 = axis true (0:Fin n)
  rw [center,show (1:Fin n) = 0+1 by simp,Shear.side_next hn,axis,initial,if_pos rfl,turn_comp]
  congr 1
  push_cast
  ring

theorem small_turns (hn : 5 ≤ n) (t : ℕ) :
    Varies n (axis true (0:Fin n)) (fun a => blocks (smallBlock (4*n*a)) t)
      (blocks (pairList 1 2) t) (t*(width n 0+width n 2)) ∧
    Centered (axis true (0:Fin n)) (blocks (pairList 1 2) t) (1-2*(t:Fin n)) 1 := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero]
    exact ⟨start _ [],head_chord hn⟩
  | succ t ih =>
    obtain ⟨h,g⟩ := ih
    let i : Fin n := 1-2*(t:Fin n)
    have g₁ := (g.forward hn).up hn
    rw [Nat.cast_one,show 1-2*(t:Fin n)+1+1 = i+2 by unfold i;ring] at g₁
    have h₁ := h.long (h:=0) hn g (by omega)
    have h₂ := h₁.short (h:=2) hn g₁ (by omega)
    have g₂ := (g₁.backward hn).down (h:=1) hn
    have he : i+2-((2+1:ℕ):Fin n) = -2*(t:Fin n) := by unfold i;push_cast;ring
    rw [he] at h₂
    have he' : i+2-((1+2:ℕ):Fin n) = -2*(t:Fin n) := by unfold i;push_cast;ring
    rw [he'] at g₂
    constructor
    · rw [blocks_succ,pair_small,Nat.cast_succ,add_one_mul,
        ← add_assoc (t*(width n 0+width n 2):ℝ)]
      simpa only [blocks_succ,smallBlock,i,List.append_assoc,List.singleton_append] using h₂
    · rw [blocks_succ,pair_small,Nat.cast_succ,show 1-2*((t:Fin n)+1) = -2*(t:Fin n)-1 by ring]
      simpa only [List.append_assoc,List.singleton_append] using g₂

end Polygon.Transfer.Shear.Core.Arms
