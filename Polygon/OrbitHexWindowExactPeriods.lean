import Polygon.OrbitHexWindowExactTrack

/-! # Exact crossings of all four primitive reflection patterns

The checks cover every positive integer parameter, including both
pieces of each long path. The initial auxiliary reflection fixes the
launch vertex and is removed before testing the open sides. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Crossing
open Real OrbitMark Physical Transfer Transfer.Shear.Billiard
set_option maxHeartbeats 2200000

private lemma tail_append {u : Word} (h : u ≠ []) (w : Word) :
    (u++w).tail = u.tail ++ w := by
  cases u with
  | nil => contradiction
  | cons _ _ => rfl

private lemma next0 : (0:Label)+1 = 1 := by decide
private lemma next1 : (1:Label)+1 = 2 := by decide
private lemma next2 : (2:Label)+1 = 3 := by decide
private lemma next3 : (3:Label)+1 = 4 := by decide
private lemma next4 : (4:Label)+1 = 5 := by decide
private lemma next5 : (5:Label)+1 = 0 := by decide

/- Each period is an affine translation. In the signed areas the products
of two translation parameters cancel, leaving linear inequalities. -/
local macro "crossings" : tactic => `(tactic| (
    intro tail ht
    simp only [List.cons_append,List.nil_append,follow_cons,signs,Physical.point_zero,
      next0,next1,next2,next3,next4,next5,v0,v1,v2,v3,v4,v5,f0,f1,f2,f3,f4,f5,
      lat_sub,left_negative,right_positive]
    ring_nf at ht ⊢
    refine And.intro ?_ ?_ <;> repeat' apply And.intro
    all_goals first | exact ht | linarith
  ))

theorem path01 {b : ℕ} (hb : 0 < b) :
    Follow (vertex 6 0) (run (aux01 b).tail (vertex 6 1)) (aux01 b).tail := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  let P (k : ℕ) := lat 1 (-9*(k:ℝ))
  let Q (k : ℕ) := lat 0 (1+36*(b:ℝ)-9*(k:ℝ))
  have h₀ : Track (lat 1 0) (fire 0 (lat 0 (1+36*(b:ℝ)))) [2,4,0,2,4] (P 1) (Q 1) := by
    unfold P Q
    push_cast
    crossings
  have hm (k : ℕ) (hk : 1 ≤ k) (hk' : k < 4*b) :
      Track (P k) (Q k) [0,2,4,0,2,4] (P (k+1)) (Q (k+1)) := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk₂ : (k:ℝ)+1 ≤ 4*b := by exact_mod_cast hk'
    unfold P Q
    push_cast
    crossings
  have h := tail_run P Q [0,2,4,0,2,4] (4*b) (by omega) h₀ hm (by decide)
  rw [v0,v1,(aux01_move b).forward_tail (aux01_head hb)]
  have he : fire 0 (run (aux01 b) (vertex 6 1)) = fire 0 (lat 0 (1+36*(b:ℝ))) := by
    rw [v1,aux01_move]
    congr 2
    ring
  rw [v1,aux01_move] at he
  rw [he]
  exact h.follow

theorem path12 {b : ℕ} (hb : 0 < b) :
    Follow (vertex 6 1) (run (aux12 b).tail (vertex 6 2)) (aux12 b).tail := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  let P (k : ℕ) := lat (9*(k:ℝ)) (1-9*(k:ℝ))
  let Q (k : ℕ) := lat (-1-36*(b:ℝ)+9*(k:ℝ)) (1+36*(b:ℝ)-9*(k:ℝ))
  have h₀ : Track (lat 0 1) (fire 1 (lat (-1-36*(b:ℝ)) (1+36*(b:ℝ)))) [3,5,1,3,5] (P 1) (Q 1) := by
    unfold P Q
    push_cast
    crossings
  have hm (k : ℕ) (hk : 1 ≤ k) (hk' : k < 4*b) :
      Track (P k) (Q k) [1,3,5,1,3,5] (P (k+1)) (Q (k+1)) := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk₂ : (k:ℝ)+1 ≤ 4*b := by exact_mod_cast hk'
    unfold P Q
    push_cast
    crossings
  have h := tail_run P Q [1,3,5,1,3,5] (4*b) (by omega) h₀ hm (by decide)
  rw [v1,v2,(aux12_move b).forward_tail (aux12_head hb)]
  have he : fire 1 (run (aux12 b) (vertex 6 2)) = fire 1 (lat (-1-36*(b:ℝ)) (1+36*(b:ℝ))) := by
    rw [v2,aux12_move]
    congr 2
    ring
  rw [v2,aux12_move] at he
  rw [he]
  exact h.follow

theorem path02 {b : ℕ} (hb : 0 < b) :
    Follow (vertex 6 0) (run (aux02 b).tail (vertex 6 2)) (aux02 b).tail := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  let P (k : ℕ) := lat (1+3*(k:ℝ)) (-6*(k:ℝ))
  let Q (k : ℕ) := lat (-1-36*(b:ℝ)+3*(k:ℝ)) (1+72*(b:ℝ)-6*(k:ℝ))
  have h₀ : Track (lat 1 0) (fire 0 (lat (-1-36*(b:ℝ)) (1+72*(b:ℝ)))) [1,2,3,4,5] (P 1) (Q 1) := by
    unfold P Q
    push_cast
    crossings
  have hm (k : ℕ) (hk : 1 ≤ k) (hk' : k < 4*b) :
      Track (P k) (Q k) [0,1,2,3,4,5] (P (k+1)) (Q (k+1)) := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk₂ : (k:ℝ)+1 ≤ 4*b := by exact_mod_cast hk'
    unfold P Q
    push_cast
    crossings
  have h := tail_run P Q [0,1,2,3,4,5] (4*b) (by omega) h₀ hm (by decide)
  rw [v0,v2,(aux02_move b).forward_tail (aux02_head hb)]
  have he : fire 0 (run (aux02 b) (vertex 6 2)) = fire 0 (lat (-1-36*(b:ℝ)) (1+72*(b:ℝ))) := by
    rw [v2,aux02_move]
    congr 2
    ring
  rw [v2,aux02_move] at he
  rw [he]
  let U (k : ℕ) := lat (1+12*(b:ℝ)+2*(k:ℝ)) (-24*(b:ℝ)-4*(k:ℝ))
  let V (k : ℕ) := lat (-1-24*(b:ℝ)+2*(k:ℝ)) (1+48*(b:ℝ)-4*(k:ℝ))
  have ht (k : ℕ) (_ : 0 ≤ k) (hk : k < 0+12*b) :
      Track (U k) (V k) [1,4] (U (k+1)) (V (k+1)) := by
    have hk₁ : (0:ℝ) ≤ k := by positivity
    have hk₂ : (k:ℝ)+1 ≤ 12*b := by exact_mod_cast (show k+1 ≤ 12*b by omega)
    unfold U V
    push_cast
    crossings
  have ht' := repeat_run U V [1,4] 0 (12*b) ht
  have hp : P (4*b) = U 0 := by unfold P U; push_cast; congr 1 <;> ring
  have hq : Q (4*b) = V 0 := by unfold Q V; push_cast; congr 1 <;> ring
  rw [hp,hq] at h
  unfold aux02
  have ht₀ : repeatW [0,1,2,3,4,5] (4*b) ≠ [] := by
    intro h'
    have he' := congrArg List.length h'
    rw [repeat_length,List.length_nil] at he'
    simp at he'
    omega
  rw [tail_append ht₀]
  exact (h.append ht').follow

theorem pathAlt {b : ℕ} (hb : 0 < b) :
    Follow (vertex 6 2) (run (auxAlt b).tail (vertex 6 0)) (auxAlt b).tail := by
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  let P (k : ℕ) := lat (-1-3*(k:ℝ)) (1-3*(k:ℝ))
  let Q (k : ℕ) := lat (1+36*(b:ℝ)-3*(k:ℝ)) (36*(b:ℝ)-3*(k:ℝ))
  have h₀ : Track (lat (-1) 1) (fire 1 (lat (1+36*(b:ℝ)) (36*(b:ℝ)))) [0,5,4,3,2] (P 1) (Q 1) := by
    unfold P Q
    push_cast
    crossings
  have hm (k : ℕ) (hk : 1 ≤ k) (hk' : k < 4*b) :
      Track (P k) (Q k) [1,0,5,4,3,2] (P (k+1)) (Q (k+1)) := by
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk₂ : (k:ℝ)+1 ≤ 4*b := by exact_mod_cast hk'
    unfold P Q
    push_cast
    crossings
  have h := tail_run P Q [1,0,5,4,3,2] (4*b) (by omega) h₀ hm (by decide)
  rw [v2,v0,(auxAlt_move b).forward_tail (auxAlt_head hb)]
  have he : fire 1 (run (auxAlt b) (vertex 6 0)) = fire 1 (lat (1+36*(b:ℝ)) (36*(b:ℝ))) := by
    rw [v0,auxAlt_move]
    congr 2
    ring
  rw [v0,auxAlt_move] at he
  rw [he]
  let U (k : ℕ) := lat (-1-12*(b:ℝ)-2*(k:ℝ)) (1-12*(b:ℝ)-2*(k:ℝ))
  let V (k : ℕ) := lat (1+24*(b:ℝ)-2*(k:ℝ)) (24*(b:ℝ)-2*(k:ℝ))
  have ht (k : ℕ) (_ : 0 ≤ k) (hk : k < 0+12*b) :
      Track (U k) (V k) [0,3] (U (k+1)) (V (k+1)) := by
    have hk₁ : (0:ℝ) ≤ k := by positivity
    have hk₂ : (k:ℝ)+1 ≤ 12*b := by exact_mod_cast (show k+1 ≤ 12*b by omega)
    unfold U V
    push_cast
    crossings
  have ht' := repeat_run U V [0,3] 0 (12*b) ht
  have hp : P (4*b) = U 0 := by unfold P U; push_cast; congr 1 <;> ring
  have hq : Q (4*b) = V 0 := by unfold Q V; push_cast; congr 1 <;> ring
  rw [hp,hq] at h
  unfold auxAlt
  have ht₀ : repeatW [1,0,5,4,3,2] (4*b) ≠ [] := by
    intro h'
    have he' := congrArg List.length h'
    rw [repeat_length,List.length_nil] at he'
    simp at he'
    omega
  rw [tail_append ht₀]
  exact (h.append ht').follow

end Polygon.Hexagon.Packet.Crossing

