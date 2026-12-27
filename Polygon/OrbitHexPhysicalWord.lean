import Polygon.OrbitHexPhysicalBase

/-! The periodic reflection words of the three Eisenstein arms.  The initial
auxiliary reflection preserves the departing vertex, and is deleted when
counting actual hits. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark Transfer

lemma fire_inv (i : Label) (x : Plane) : fire i (fire i x) = x := by
  have h : fire i x - vertex 6 i =
      (2 * inner ℝ (side i) (x-vertex 6 i)) • side i - (x-vertex 6 i) := by
    rw [fire_eq]; abel
  rw [fire_eq,h,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    side_unit (by decide)]
  module

def run : Word → Plane → Plane
  | [] => id
  | i :: w => fun p => fire i (run w p)

lemma run_append (u v : Word) (p : Plane) : run (u ++ v) p = run u (run v p) := by
  induction u with
  | nil => rfl
  | cons i u ih => simp only [List.cons_append,run,ih]

lemma run_inverse (w : Word) (p : Plane) : run w.reverse (run w p) = p := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    simp only [List.reverse_cons,run_append,run,id_eq,fire_inv]
    exact ih

lemma unfolded_eq (j : Label) (w : Word) : unfolded j w 0 = run w (vertex 6 j) := by
  induction w with
  | nil => exact point_zero j
  | cons i w ih => simp only [unfolded,ih]; rfl

def repeatW (w : Word) : ℕ → Word
  | 0 => []
  | k+1 => w ++ repeatW w k

lemma repeat_length (w : Word) (k : ℕ) : (repeatW w k).length = w.length*k := by
  induction k with
  | zero => simp [repeatW]
  | succ k ih => rw [repeatW,List.length_append,ih]; ring

def Moves (w : Word) (c d : ℝ) := ∀ a b : ℝ, run w (lat a b) = lat (a+c) (b+d)

variable {u v : Word} {c d e f : ℝ}

lemma Moves.append (h : Moves u c d) (k : Moves v e f) : Moves (u++v) (c+e) (d+f) := by
  intro a b
  rw [run_append,k,h]
  congr 1 <;> ring

lemma Moves.repeat (h : Moves u c d) (k : ℕ) : Moves (repeatW u k) (c*k) (d*k) := by
  induction k with
  | zero => intro a b; simp [repeatW,run]
  | succ k ih =>
    rw [repeatW]
    convert h.append ih using 1 <;> push_cast <;> ring

lemma Moves.back (h : Moves u c d) (a b : ℝ) : run u.reverse (lat a b) = lat (a-c) (b-d) := by
  have he := run_inverse u (lat (a-c) (b-d))
  rwa [h,sub_add_cancel,sub_add_cancel] at he

lemma Moves.forward_tail {i : Label} (h : Moves u c d) (hu : u = i :: u.tail) (a b : ℝ) :
    run u.tail (lat a b) = fire i (lat (a+c) (b+d)) := by
  have hx := h a b
  conv_lhs at hx => rw [hu,run]
  rw [← hx,fire_inv]

lemma Moves.back_tail {i : Label} (h : Moves u c d) (hu : u = i :: u.tail)
    (a b : ℝ) (hp : fire i (lat a b) = lat a b) :
    run u.tail.reverse (lat a b) = lat (a-c) (b-d) := by
  have hx := h.back a b
  conv_lhs at hx => rw [hu,List.reverse_cons,run_append]; simp only [run,id_eq,hp]
  exact hx

def aux01 (b : ℕ) := repeatW [0,2,4,0,2,4] (4*b)
def aux12 (b : ℕ) := repeatW [1,3,5,1,3,5] (4*b)
def aux02 (b : ℕ) := repeatW [0,1,2,3,4,5] (4*b) ++ repeatW [1,4] (12*b)
def auxAlt (b : ℕ) := repeatW [1,0,5,4,3,2] (4*b) ++ repeatW [0,3] (12*b)

def w01 (b : ℕ) := (aux01 b).tail
def w12 (b : ℕ) := (aux12 b).tail
def w20 (b : ℕ) (o : Bool) := if o then (aux02 b).tail.reverse else (auxAlt b).tail

lemma aux01_head {b : ℕ} (hb : 0 < b) : aux01 b = 0 :: (aux01 b).tail := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*b ≠ 0 by omega)
  unfold aux01
  rw [hk]
  rfl

lemma aux01_move (b : ℕ) : Moves (aux01 b) (0) (36*b) := by
  have h0 : Moves [0,2,4,0,2,4] (0) (9) := by
    intro a b
    simp only [run,id_eq,f0,f2,f4]
    congr 1 <;> ring
  unfold aux01
  convert h0.repeat (4*b) using 1 <;> push_cast <;> ring

lemma aux12_head {b : ℕ} (hb : 0 < b) : aux12 b = 1 :: (aux12 b).tail := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*b ≠ 0 by omega)
  unfold aux12
  rw [hk]
  rfl

lemma aux12_move (b : ℕ) : Moves (aux12 b) (-36*b) (36*b) := by
  have h0 : Moves [1,3,5,1,3,5] (-9) (9) := by
    intro a b
    simp only [run,id_eq,f1,f3,f5]
    congr 1 <;> ring
  unfold aux12
  convert h0.repeat (4*b) using 1 <;> push_cast <;> ring

lemma aux02_head {b : ℕ} (hb : 0 < b) : aux02 b = 0 :: (aux02 b).tail := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*b ≠ 0 by omega)
  unfold aux02
  rw [hk]
  rfl

lemma aux02_move (b : ℕ) : Moves (aux02 b) (-36*b) (72*b) := by
  have h0 : Moves [0,1,2,3,4,5] (-3) (6) := by
    intro a b
    simp only [run,id_eq,f0,f1,f2,f3,f4,f5]
    congr 1 <;> ring
  have h1 : Moves [1,4] (-2) (4) := by
    intro a b
    simp only [run,id_eq,f1,f4]
    congr 1 <;> ring
  unfold aux02
  convert (h0.repeat (4*b)).append (h1.repeat (12*b)) using 1 <;> push_cast <;> ring

lemma auxAlt_head {b : ℕ} (hb : 0 < b) : auxAlt b = 1 :: (auxAlt b).tail := by
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show 4*b ≠ 0 by omega)
  unfold auxAlt
  rw [hk]
  rfl

lemma auxAlt_move (b : ℕ) : Moves (auxAlt b) (36*b) (36*b) := by
  have h0 : Moves [1,0,5,4,3,2] (3) (3) := by
    intro a b
    simp only [run,id_eq,f1,f0,f5,f4,f3,f2]
    congr 1 <;> ring
  have h1 : Moves [0,3] (2) (2) := by
    intro a b
    simp only [run,id_eq,f0,f3]
    congr 1 <;> ring
  unfold auxAlt
  convert (h0.repeat (4*b)).append (h1.repeat (12*b)) using 1 <;> push_cast <;> ring

lemma w20_length (b : ℕ) (o : Bool) : (w20 b o).length = 48*b-1 := by
  cases o <;> simp [w20,aux02,auxAlt,repeat_length] <;> omega

end Polygon.Hexagon.Physical

