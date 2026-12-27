import Polygon.OrbitArmPairs
import Polygon.OrbitArmInsert
import Polygon.OrbitArmInterceptEnds

/-! # All outer turns of a side period, with the correct conjugating prefixes -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

theorem side_turns (hn : 5 ≤ n) (t : ℕ) :
    Varies n (axis false (0:Fin n)) (fun a => blocks (sideBlock (4*n*a)) t)
      (blocks (pairList 0 (-1)) t) (t*width n 1) ∧
    Centered (axis false (0:Fin n)) (blocks (pairList 0 (-1)) t) (2*(t:Fin n)) 0 := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul]
    exact ⟨start _ [],by
      change center (0:Fin n) 0 = axis false 0
      simp [center,axis_side,turn,rot_apply]⟩
  | succ t ih =>
    obtain ⟨h,g⟩ := ih
    have hf := g.forward hn
    rw [Nat.cast_zero,add_zero] at hf
    have hg := hf.up hn
    have ht := (h.fixed [2*(t:Fin n)]).long (h:=1) hn hg (by omega)
    have hj := (hg.forward hn).down (h:=0) hn
    constructor
    · simpa only [blocks_succ,pair_side,sideBlock,Nat.cast_succ,add_one_mul,List.append_assoc,
        List.singleton_append] using ht
    · rw [blocks_succ,pair_side,Nat.cast_succ]
      rw [show 2*((t:Fin n)+1) = 2*(t:Fin n)+1+↑(0+2:ℕ)-1 by push_cast;ring]
      simpa only [List.append_assoc,List.singleton_append] using hj

end Polygon.Transfer.Shear.Core.Arms
