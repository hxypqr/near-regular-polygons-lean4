import Polygon.OrbitArmSmallTurns

/-! # Four outer turns with conjugation at each individual crossing -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark OrbitMark.Closing
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n] {e : Plane} {i : Fin n} {p : List (Fin n)} {h : ℕ}

theorem large_turns (hn : 5 ≤ n) (t : ℕ) :
    Varies n (axis true (0:Fin n)) (fun a => blocks (largeBlock (4*n*a)) t)
      (blocks (pairList 0 3) t) (t*(width n 0+width n 2+width n 2+width n 4)) ∧
    Centered (axis true (0:Fin n)) (blocks (pairList 0 3) t) (1-6*(t:Fin n)) 1 := by
  induction t with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_mul,sub_zero]
    exact ⟨start _ [],head_chord hn⟩
  | succ t ih =>
    obtain ⟨h,g⟩ := ih
    let i : Fin n := 1-6*(t:Fin n)
    have h₁ := h.short (h:=0) hn g (by omega)
    have g₁ := (g.backward hn).up hn
    have he : 1-6*(t:Fin n)-((0+1:ℕ):Fin n) = -6*(t:Fin n) := by push_cast;ring
    rw [he] at h₁
    rw [Nat.cast_one,show 1-6*(t:Fin n)-1 = -6*(t:Fin n) by ring,
        show -6*(t:Fin n)+1 = i by unfold i;ring] at g₁
    have h₂ := h₁.plain (h:=2) hn g₁ (by omega)
    have g₂ := g₁.up hn
    have h₃ := h₂.five hn g₂
    have g₃ := (g₂.backward hn).down (h:=3) hn
    have he' : i+1-5 = -6*(t:Fin n)-3 := by unfold i;ring
    rw [he'] at h₃
    rw [show ((1+2+2:ℕ):Fin n) = 5 by norm_num,he',
        show -6*(t:Fin n)-3-1 = i-5 by unfold i;ring] at g₃
    have h₄ := h₃.plain (h:=2) hn g₃ (by omega)
    have g₄ := g₃.down (h:=1) hn
    constructor
    · rw [blocks_succ,pair_large,Nat.cast_succ,add_one_mul]
      rw [show (t:ℝ)*(width n 0+width n 2+width n 2+width n 4) +
            (width n 0+width n 2+width n 2+width n 4) =
            (t:ℝ)*(width n 0+width n 2+width n 2+width n 4)+
            width n 0+width n 2+width n 4+width n 2 by ring]
      simpa only [blocks_succ,largeBlock,i,List.append_assoc,List.singleton_append] using h₄
    · rw [blocks_succ,pair_large,Nat.cast_succ,show 1-6*((t:Fin n)+1) = i-5-1 by unfold i;ring]
      simpa only [List.append_assoc,List.singleton_append] using g₄

end Polygon.Transfer.Shear.Core.Arms
