import Polygon.OrbitShearCoreLoop

/-! # Physical edge indices for the span-one and span-two arms -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open scoped Fin.CommRing
variable {n : ℕ} [NeZero n]

def row (i : Fin n) (h : ℕ) : ℕ → List (Fin n)
  | 0 => []
  | r+1 => i :: row (i+(h:Fin n)) h r

def sideBlock (m t : ℕ) : List (Fin n) :=
  (2*(t:Fin n) : Fin n) :: row (2*(t:Fin n)+1 : Fin n) 2 (m+1)

def largeBlock (m t : ℕ) : List (Fin n) :=
  let i : Fin n := 1 - 6*(t:Fin n)
  row i 1 (m-1) ++ row i 3 m ++
    row (i+1) 5 (if n = 5 then 1 else m-1) ++ row (i-5) 3 m

def smallBlock (m t : ℕ) : List (Fin n) :=
  let i : Fin n := 1 - 2*(t:Fin n)
  row i 1 (m+1) ++ row (i+2) 3 (m-1)

def blocks (B : ℕ → List (Fin n)) (l : ℕ) := (List.range l).flatMap B

def side (a b : ℕ) : List (Fin n) :=
  (blocks (sideBlock (4*n*a)) (2*n*b)).drop 1

def chord (a b : ℕ) : List (Fin n) :=
  blocks (largeBlock (4*n*a)) (2*n*b) ++ blocks (smallBlock (4*n*a)) (2*n*b)

lemma row_length (i : Fin n) (h m : ℕ) : (row i h m).length = m := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => simp [row,ih]

lemma row_loop (i z : Fin n) (h m : ℕ) :
    row (z+i) h (2*m) = Core.loop i (i-(h:Fin n)) z m := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Nat.mul_succ, row, row, Core.loop,
      show z+i+(h:Fin n) = z+i+i-(i-(h:Fin n)) by abel,
      show z+i+i-(i-(h:Fin n))+(h:Fin n) = z+Core.step i (i-(h:Fin n))+i by unfold Core.step;abel,
      ih]

lemma cast_period (n : ℕ) [NeZero n] : (n : Fin n) = 0 := by
  apply (ZMod.finEquiv n).injective
  rw [map_natCast,ZMod.natCast_self,map_zero]

def Periodic (B : ℕ → List (Fin n)) : Prop := ∀ t, B (n+t) = B t

lemma periodic_side (m : ℕ) : Periodic (sideBlock (n:=n) m) := by
  intro t
  simp [sideBlock,Nat.cast_add]

lemma periodic_large (m : ℕ) : Periodic (largeBlock (n:=n) m) := by
  intro t
  simp [largeBlock,Nat.cast_add]

lemma periodic_small (m : ℕ) : Periodic (smallBlock (n:=n) m) := by
  intro t
  simp [smallBlock,Nat.cast_add]

omit [NeZero n] in
lemma blocks_succ (B : ℕ → List (Fin n)) (k : ℕ) :
    blocks B (k+1) = blocks B k ++ B k := by
  simp [blocks,List.range_succ]

omit [NeZero n] in
lemma blocks_translate {B : ℕ → List (Fin n)} (h : Periodic B) (k : ℕ) :
    blocks B (n+k) = blocks B n ++ blocks B k := by
  induction k with
  | zero => simp [blocks]
  | succ k ih =>
    rw [← Nat.add_assoc,blocks_succ,ih,h,blocks_succ,List.append_assoc]

def copies (w : List (Fin n)) : ℕ → List (Fin n)
  | 0 => []
  | m+1 => w ++ copies w m

omit [NeZero n] in
theorem blocks_period {B : ℕ → List (Fin n)} (h : Periodic B) (k : ℕ) :
    blocks B (n*k) = copies (blocks B n) k := by
  induction k with
  | zero => simp [blocks,copies]
  | succ k ih =>
    rw [Nat.mul_succ,Nat.add_comm,blocks_translate h,ih,copies]

lemma row_add (i : Fin n) (h u v : ℕ) :
    row i h (u+v) = row i h u ++ row (i+(u:Fin n)*(h:Fin n)) h v := by
  induction u generalizing i with
  | zero => simp [row]
  | succ u ih =>
    rw [Nat.succ_add,row,row,ih,List.cons_append]
    rw [Nat.cast_succ,add_mul,one_mul]
    rw [show i+(h:Fin n)+(u:Fin n)*(h:Fin n) = i+((u:Fin n)*(h:Fin n)+(h:Fin n)) by abel]

theorem row_period (i : Fin n) (h a : ℕ) :
    row i h (4*n*a) = copies (Core.loop i (i-(h:Fin n)) 0 n) (2*a) := by
  have hs (k : ℕ) : row i h (2*n*k) = copies (Core.loop i (i-(h:Fin n)) 0 n) k := by
    induction k with
    | zero => simp [row,copies]
    | succ k ih =>
      have he := row_loop i 0 h n
      rw [zero_add] at he
      rw [Nat.mul_succ,Nat.add_comm,row_add,he,copies]
      simp only [Nat.cast_mul,cast_period n,mul_zero,zero_mul,add_zero,ih]
  rw [show 4*n*a = 2*n*(2*a) by ring,hs]

end Polygon.Transfer.Shear.Core.Arms
