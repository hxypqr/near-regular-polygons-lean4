import Polygon.CompressionField

/-! # Uniform contraction of products of four blocks

A positive term without a contracting factor has size at most 1.
Among the eight paths through four blocks one carries a contracting
factor and has size at least 1. Its surplus pays for all seven other
paths, giving the exponent-independent factor 1-(1-ρ)/8.
-/

noncomputable section
namespace Polygon
namespace Compression

open Unfolding Finset

variable {n : ℕ}

def Contract.δ (T : Contract n) := (1-T.ρ)/8
def Contract.η (T : Contract n) := 1-T.δ

theorem Contract.δ_pos (T : Contract n) : 0 < T.δ := by
  unfold δ
  linarith [T.lt_one]

theorem Contract.η_pos (T : Contract n) : 0 < T.η := by
  unfold η δ
  linarith [T.nonneg]

theorem Contract.η_lt (T : Contract n) : T.η < 1 := by
  unfold η
  linarith [T.δ_pos]

structure Cell (T : Contract n) (x : ground n) : Prop where
  le : ‖T.σ x‖ ≤ x.val
  alt : x.val ≤ 1 ∨ ‖T.σ x‖ ≤ T.ρ*x.val

def Strong (T : Contract n) (x : ground n) :=
  1 ≤ x.val ∧ ‖T.σ x‖ ≤ T.ρ*x.val

variable {T : Contract n} {x y : ground n}

theorem Cell.nonneg (h : Cell T x) : 0 ≤ x.val := (norm_nonneg _).trans h.le

theorem Strong.cell (h : Strong T x) : Cell T x :=
  ⟨h.2.trans (mul_le_of_le_one_left (zero_le_one.trans h.1) T.lt_one.le),Or.inr h.2⟩

theorem Cell.mul (hx : Cell T x) (hy : Cell T y) : Cell T (x*y) := by
  constructor
  · rw [map_mul,norm_mul,Subfield.coe_mul]
    exact mul_le_mul hx.le hy.le (norm_nonneg _) hx.nonneg
  · rw [map_mul,norm_mul,Subfield.coe_mul]
    rcases hx.alt with h|h
    · rcases hy.alt with h'|h'
      · exact Or.inl (mul_le_one₀ h hy.nonneg h')
      · exact Or.inr ((mul_le_mul hx.le h' (norm_nonneg _) hx.nonneg).trans_eq (by ring))
    · exact Or.inr ((mul_le_mul h hy.le (norm_nonneg _)
        (mul_nonneg T.nonneg hx.nonneg)).trans_eq (by ring))

theorem Strong.mul_right (hx : Strong T x) (hy : Cell T y) (hy' : 1 ≤ y.val) :
    Strong T (x*y) := by
  unfold Strong
  rw [map_mul,norm_mul,Subfield.coe_mul]
  exact ⟨one_le_mul_of_one_le_of_one_le hx.1 hy',
    (mul_le_mul hx.2 hy.le (norm_nonneg _)
      (mul_nonneg T.nonneg hx.cell.nonneg)).trans_eq (by ring)⟩

theorem Strong.mul_left (hy : Strong T y) (hx : Cell T x) (hx' : 1 ≤ x.val) :
    Strong T (x*y) := by rw [mul_comm]; exact hy.mul_right hx hx'

theorem Cell.allowance (hx : Cell T x) : ‖T.σ x‖ ≤ T.η*x.val + T.δ := by
  unfold Contract.η
  rcases hx.alt with h|h
  · nlinarith [T.δ_pos,hx.le]
  · have he : T.ρ = 1-8*T.δ := by unfold Contract.δ; ring
    rw [he] at h
    nlinarith [T.δ_pos,hx.nonneg]

theorem Strong.surplus (hx : Strong T x) : ‖T.σ x‖ ≤ T.η*x.val - 7*T.δ := by
  unfold Contract.η
  have h := hx.2
  rw [show T.ρ = 1-8*T.δ by unfold Contract.δ; ring] at h
  nlinarith [T.δ_pos,hx.1]

theorem eight {ι : Type} [Fintype ι] (hc : Fintype.card ι = 8)
    (f : ι → ground n) (h : ∀ i, Cell T (f i)) (hs : ∃ i, Strong T (f i)) :
    ‖T.σ (∑ i, f i)‖ ≤ T.η*(∑ i, f i).val := by
  classical
  obtain ⟨i,hi⟩ := hs
  have he : (univ.erase i).card = 7 := by rw [card_erase_of_mem (mem_univ _),card_univ,hc]
  change ‖T.σ (∑ i, f i)‖ ≤ T.η*(ground n).subtype (∑ i, f i)
  rw [map_sum,map_sum]
  apply le_trans (norm_sum_le _ _)
  rw [← add_sum_erase _ _ (mem_univ i),← add_sum_erase univ (fun j => (ground n).subtype (f j))
    (mem_univ i)]
  refine (add_le_add hi.surplus (sum_le_sum (s := univ.erase i) fun j _ =>
    (h j).allowance)).trans ?_
  rw [sum_add_distrib,← mul_sum,sum_const,he,nsmul_eq_mul]
  simp only [Subfield.subtype_apply]
  exact le_of_eq (by push_cast;ring)

abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin 2) (ground n)

/-- The row r of a shear specifies its only nonzero off-diagonal.
The positive run length is t+1. Middle blocks carry their chord index. -/
inductive Block (n : ℕ) where
  | shear (r : Fin 2) (t : ℕ)
  | middle (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ n-3)

def Block.matrix : Block n → Mat n
  | .shear r t => Matrix.of fun i j =>
      if i = j then 1 else if i = r then (↑(t+1:ℕ))*u n 2 else 0
  | .middle k _ _ => Matrix.of fun i j => u n (k+(1-i.val)+j.val)

def compatible : Block n → Block n → Prop
  | .shear r _, .shear s _ => r ≠ s
  | _, _ => True

variable (T : Contract n) (hn : 5 ≤ n)
include hn

theorem strong_u (k : ℕ) (hk : 2 ≤ k) (hk' : k ≤ n-2) :
    Strong T (u n k) :=
  ⟨at_least_one hn (by omega) (by omega),T.bound k hk hk'⟩

theorem strong_run (t : ℕ) : Strong T ((↑(t+1:ℕ))*u n 2) := by
  have hc : (↑(t+1:ℕ) : ground n).val = ((t+1:ℕ):ℝ) :=
    map_natCast (ground n).subtype _
  have hu := strong_u T hn 2 le_rfl (by omega)
  unfold Strong
  rw [Subfield.coe_mul,hc,map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact ⟨one_le_mul_of_one_le_of_one_le (by simp) hu.1,
    (mul_le_mul_of_nonneg_left hu.2 (Nat.cast_nonneg (t+1))).trans_eq (by ring)⟩

theorem chord_cell (k : ℕ) (hk : 1 ≤ k) (hk' : k < n) : Cell T (u n k) := by
  have ho : Cell T (u n 1) := by rw [u_one hn]; exact ⟨by simp, Or.inl (by simp)⟩
  by_cases he : k = 1
  · subst k; exact ho
  by_cases he' : k = n-1
  · rw [he',reflect hn (by omega)]
    exact ho
  exact (strong_u T hn k (by omega) (by omega)).cell

theorem Block.cell (a : Block n) (i j) : Cell T (a.matrix i j) := by
  cases a with
  | shear r t =>
    simp only [matrix,Matrix.of_apply]
    split
    · exact ⟨by simp, Or.inl (by simp)⟩
    split
    · exact (strong_run T hn _).cell
    exact ⟨by simp,Or.inl (by simp)⟩
  | middle k lo hi => exact chord_cell T hn _ (by omega) (by omega)

theorem Block.diag (a : Block n) (i) : 1 ≤ (a.matrix i i).val := by
  cases a with
  | shear r t => simp [matrix]
  | middle k lo hi => exact at_least_one hn (by omega) (by omega)

private theorem pair_access {a b : Block n} (hc : compatible a b) (i j : Fin 2)
    (hne : i ≠ j) :
    (1 ≤ (a.matrix i j).val ∨ 1 ≤ (b.matrix i j).val) ∧
    (∃ k, Strong T (a.matrix i k) ∨ Strong T (b.matrix i k)) := by
  cases a with
  | middle k hlo hhi =>
    simp only [Block.matrix,Matrix.of_apply]
    exact ⟨Or.inl (at_least_one hn (by omega) (by omega)),
      i,Or.inl (strong_u T hn _ (by omega) (by omega))⟩
  | shear r t =>
    cases b with
    | middle k hlo hhi =>
      simp only [Block.matrix,Matrix.of_apply]
      exact ⟨Or.inr (at_least_one hn (by omega) (by omega)),
        i,Or.inr (strong_u T hn _ (by omega) (by omega))⟩
    | shear s w =>
      change r ≠ s at hc
      by_cases h : i = r
      · have ht : Strong T ((Block.shear r t : Block n).matrix i j) := by
          simp only [Block.matrix,Matrix.of_apply,if_neg hne,if_pos h]
          exact strong_run T hn t
        exact ⟨Or.inl ht.1,j,Or.inl ht⟩
      · have h' : i = s := by omega
        have ht : Strong T ((Block.shear s w : Block n).matrix i j) := by
          simp only [Block.matrix,Matrix.of_apply,if_neg hne,if_pos h']
          exact strong_run T hn w
        exact ⟨Or.inr ht.1,j,Or.inr ht⟩

include T in
private theorem positive_path {a b : Block n} (hc : compatible a b) (i j : Fin 2) :
    ∃ k, 1 ≤ (a.matrix i k * b.matrix k j).val := by
  by_cases h : i = j
  · subst j
    exact ⟨i,one_le_mul_of_one_le_of_one_le (a.diag hn _) (b.diag hn _)⟩
  rcases (pair_access T hn hc i j h).1 with ha|hb
  · exact ⟨j,one_le_mul_of_one_le_of_one_le ha (b.diag hn _)⟩
  exact ⟨i,one_le_mul_of_one_le_of_one_le (a.diag hn _) hb⟩

private theorem strong_path {a b : Block n} (hc : compatible a b) (i : Fin 2) :
    ∃ j k, Strong T (a.matrix i k * b.matrix k j) := by
  obtain ⟨j,hj⟩ := (pair_access T hn hc i (1-i : Fin 2) (by fin_cases i <;> decide)).2
  rcases hj with ha|hb
  · exact ⟨j,j,ha.mul_right (b.cell T hn _ _) (b.diag hn _)⟩
  exact ⟨j,i,hb.mul_left (a.cell T hn _ _) (a.diag hn _)⟩

theorem four {a b c d : Block n} (hab : compatible a b) (hcd : compatible c d)
    (i j : Fin 2) :
    ‖T.σ ((a.matrix * b.matrix * (c.matrix * d.matrix)) i j)‖ ≤
      T.η * ((a.matrix * b.matrix * (c.matrix * d.matrix)) i j).val := by
  let f := fun p : Fin 2 × Fin 2 × Fin 2 =>
    (a.matrix i p.2.2 * b.matrix p.2.2 p.1) * (c.matrix p.1 p.2.1 * d.matrix p.2.1 j)
  have he : (a.matrix * b.matrix * (c.matrix * d.matrix)) i j = ∑ p, f p := by
    simp only [Matrix.mul_apply,Fintype.sum_prod_type,f,Finset.sum_mul,Finset.mul_sum]
  rw [he]
  refine eight (by simp) f (fun p => ((a.cell T hn _ _).mul (b.cell T hn _ _)).mul
    ((c.cell T hn _ _).mul (d.cell T hn _ _))) ?_
  obtain ⟨k,r,hr⟩ := strong_path T hn hab i
  obtain ⟨s,hs⟩ := positive_path (T := T) hn hcd k j
  exact ⟨(k,s,r),hr.mul_right ((c.cell T hn _ _).mul (d.cell T hn _ _)) hs⟩

omit hn

def Bound (T : Contract n) (r : ℝ) (A : Mat n) : Prop :=
  ∀ i j, ‖T.σ (A i j)‖ ≤ r*(A i j).val

theorem Bound.mul {T : Contract n} {r s : ℝ} {A B : Mat n}
    (ha : Bound T r A) (hb : Bound T s B) : Bound T (r*s) (A*B) := by
  intro i j
  change ‖T.σ ((A*B) i j)‖ ≤ (r*s)*(ground n).subtype ((A*B) i j)
  rw [Matrix.mul_apply,map_sum,map_sum,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun k _ => ?_)
  rw [map_mul,map_mul,norm_mul]
  simp only [Subfield.subtype_apply]
  exact (mul_le_mul (ha i k) (hb k j) (norm_nonneg _)
    ((norm_nonneg _).trans (ha i k))).trans_eq (by ring)

def develop (l : List (Block n)) := (l.map Block.matrix).prod

theorem Bound.one : Bound T 1 1 := by
  intro i j
  rw [Matrix.one_apply]
  split <;> simp

include hn

theorem Bound.single (a : Block n) : Bound T 1 a.matrix := by
  intro i j
  rw [one_mul]
  exact (a.cell T hn i j).le

theorem trivial_bound (l : List (Block n)) : Bound T 1 (develop l) := by
  induction l with
  | nil => exact Bound.one T
  | cons a l ih => simpa only [one_mul,develop,List.map_cons,List.prod_cons] using (Bound.single T hn a).mul ih

/-- A full block word contracts once per group of four. No bound
on the length of any merged shear run is required. -/
theorem word_bound (l : List (Block n)) (hl : l.IsChain compatible) :
    Bound T (T.η^(l.length/4)) (develop l) := by
  match l with
  | [] | [_] | [_,_] | [_,_,_] =>
    norm_num
    exact trivial_bound T hn _
  | a :: b :: c :: d :: l =>
    have hab := (List.isChain_cons_cons.mp hl).1
    have hcd : compatible c d := (List.isChain_cons_cons.mp (show
      (c::d::l).IsChain compatible from hl.tail.tail)).1
    have ih := word_bound l (show l.IsChain compatible from hl.tail.tail.tail.tail)
    have h4 : Bound T T.η (a.matrix*b.matrix*(c.matrix*d.matrix)) := four T hn hab hcd
    have hs : (a::b::c::d::l).length / 4 = l.length/4+1 := by simp; omega
    rw [hs,pow_succ',show develop (a::b::c::d::l) =
      a.matrix*b.matrix*(c.matrix*d.matrix)*develop l by simp [develop,mul_assoc]]
    exact h4.mul ih
termination_by l.length

end Compression
end Polygon
