import Polygon.CompressionRuns

/-! # Isolation from geometric data on individual words

The data needed here describe each physical piece by one reduced word,
and identify its orthonormal coordinates when one shear is left variable.
Counting, dependence on the chosen shear, and the power saving are all
handled below.
-/

noncomputable section
namespace Polygon
namespace Compression
open Unfolding Finset

variable {n : ℕ} {P : Type*}

private abbrev Symbol (n : ℕ) := Option (Fin 2 ⊕ {j : Fin n // 1 ≤ j.val ∧ j.val ≤ n-3})

private def symbol : Block n → Symbol n
  | .shear r _ => some (.inl r)
  | .middle j hlo hhi => some (.inr ⟨⟨j,by omega⟩,hlo,hhi⟩)

private def prepend : Symbol n → ℕ → List (Block n) → List (Block n)
  | none, _, l => l
  | some (.inl r), t, l => .shear r (t-1) :: l
  | some (.inr j), _, l => .middle j.val.val j.property.1 j.property.2 :: l

private def decode : {B : ℕ} → (Fin B → Symbol n) → (Fin B → ℕ) → List (Block n)
  | 0, _, _ => []
  | _+1, i, v => prepend (i 0) (v 0) (decode (fun j => i j.succ) (fun j => v j.succ))

private theorem restore (a : Block n) (l : List (Block n)) :
    prepend (symbol a) a.weight l = a :: l := by
  cases a <;> rfl

private theorem update_cons {B : ℕ} (a : ℕ) (v : Fin B → ℕ) (j : Fin B) :
    Function.update (Fin.cons a v) j.succ 1 =
      (Fin.cons a (Function.update v j 1) : Fin (B+1) → ℕ) := by
  funext i
  cases i using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero j).symm]; simp
  | succ k => by_cases hk : k = j <;> simp [hk]

private theorem update_head {B : ℕ} (a : ℕ) (v : Fin B → ℕ) :
    Function.update (Fin.cons a v) 0 1 = (Fin.cons 1 v : Fin (B+1) → ℕ) := by
  funext i
  cases i using Fin.cases <;> simp

private theorem decode_cons {B : ℕ} (a : Block n) (i : Fin B → Symbol n)
    (v : Fin B → ℕ) :
    decode (Fin.cons (symbol a) i) (Fin.cons a.weight v) = a :: decode i v := by
  simp [decode,restore]

private theorem encode (B : ℕ) (l : List (Block n)) (hl : l.length ≤ B) :
    ∃ (i : Fin B → Symbol n) (v : Fin B → ℕ),
      (∀ j, 1 ≤ v j) ∧ (∏ j, v j) = weight l ∧ decode i v = l ∧
      ∀ j, 1 < v j → ∃ (r : Fin 2) (t : ℕ), l[j.val]? = some (.shear r t) ∧
        v j = t+1 ∧ decode i (Function.update v j 1) = l.set j.val (.shear r 0) := by
  induction B generalizing l with
  | zero =>
    have h : l = [] := by simpa using hl
    subst l
    exact ⟨fun _ => none,fun _ => 1,fun _ => le_rfl,by simp [weight],rfl,
      fun _ h => False.elim (by simp at h)⟩
  | succ B ih =>
    cases l with
    | nil =>
      have hn (b : ℕ) : decode (n := n) (fun _ : Fin b => none) (fun _ => 1) = [] := by
        induction b with
        | zero => rfl
        | succ b hi => exact hi
      exact ⟨fun _ => none,fun _ => 1,fun _ => le_rfl,by simp [weight],hn _,
        fun _ h => False.elim (by simp at h)⟩
    | cons a l =>
      obtain ⟨i,v,hp,hv,he,h⟩ := ih l (by simpa using hl)
      refine ⟨Fin.cons (symbol a) i,Fin.cons a.weight v,?_,?_,?_,?_⟩
      · intro j
        cases j using Fin.cases with
        | zero => cases a <;> simp [Block.weight]
        | succ k => simpa using hp k
      · simp only [Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,hv]
        rfl
      · rw [decode_cons,he]
      · intro j
        cases j using Fin.cases with
        | zero =>
          cases a with
          | middle _ _ _ => simp [Block.weight]
          | shear r t =>
            intro _
            refine ⟨r,t,rfl,by simp [Block.weight],?_⟩
            rw [update_head]
            simp [decode,he,symbol,prepend]
        | succ k =>
          intro hk
          obtain ⟨r,t,h₁,h₂,h₃⟩ := h k (by simpa using hk)
          refine ⟨r,t,by simpa using h₁,by simpa using h₂,?_⟩
          rw [update_cons,decode_cons,h₃,Fin.val_succ,List.set_cons_succ]

/-- Geometric input: a reduced development of each straight piece, and
the coordinates of a shear run in the frame of its transported axis.
The frame takes the chord multiplicities and a copy of the word with
that shear reset to exponent one. Thus it is independent of the varied
exponent. The last implication is the physical identification for a
standard axis with matching coordinates up to sign. -/
def WordData (U : Target n) (len : P → ℝ) (period : P → Prop)
    (copy : ℕ → P → Prop) : Prop :=
  ∃ frame : (Fin n → ℕ) → List (Block n) → ℕ → Run n,
    ∀ p, ¬period p → ∃ w : Chain n, w.square.val = len p ^ 2 ∧
      Normal w.blocks ∧ 1 ≤ w.scalar.val ∧
      ∀ (j : ℕ) (r : Fin 2) (t : ℕ), w.blocks[j]? = some (.shear r t) →
        let R := frame w.coefficients (w.blocks.set j (.shear r 0)) j
        len p^2 = R.P U (t+1:ℕ) ∧ ∀ k : ℕ, R.Aligned U k (t+1:ℕ) → copy k p

theorem WordData.patterns (hn : 5 ≤ n) (hne : n ≠ 6)
    {U : Target n} {len : P → ℝ} {period : P → Prop} {copy : ℕ → P → Prop}
    (h : WordData U len period copy) : Patterns U len period copy := by
  classical
  obtain ⟨frame,h⟩ := h
  obtain ⟨C,hC⟩ := exists_nat_gt (Real.sqrt U.height)
  have hC' : U.height ≤ (C:ℝ)^2 := (Real.sqrt_le_iff.mp hC.le).2
  intro B
  let I := Fin B → Symbol n
  let e := Fintype.equivFin I
  refine ⟨B,Fintype.card I,C,fun i v => (direction (decode (e.symm i) v)).val,
    fun i a v j => frame a (decode (e.symm i) v) j.val,?_⟩
  intro p hp
  obtain ⟨w,hw,hno,hc,hg⟩ := h p hp
  refine ⟨w,hw,?_⟩
  intro hb
  obtain ⟨i,v,hv,he,hd,hj⟩ := encode B w.blocks hb
  refine ⟨e i,w.coefficients,v,hv,?_,?_,?_⟩
  · intro m hm
    rw [he]
    exact w.counting_bound hn hne hno hc C m
      (hw.le.trans (hm.trans (mul_le_mul_of_nonneg_right hC' (sq_nonneg _))))
  · simp only [e.symm_apply_apply,hd]
  · intro j hh
    obtain ⟨r,t,h₁,_,h₂⟩ := hj j hh
    dsimp only
    rw [e.symm_apply_apply,h₂]
    exact ⟨((t+1:ℕ):ℚ),by simpa only [Rat.cast_natCast] using hg j.val r t h₁⟩

/-- For any cofinal arithmetic progression of multiples there are
arbitrarily large twists avoiding the prescribed classes and admitting
only aligned competitors. -/
theorem isolate_of_words (hn : 5 ≤ n) (hne : n ≠ 6) (U : Target n)
    (len : P → ℝ) (period : P → Prop) (copy : ℕ → P → Prop)
    (hcover : WordData U len period copy) (S : Finset ℝ) (N L : ℕ) (hL : 0 < L) :
    ∃ k : ℕ, N < k ∧ L ∣ k ∧
      (∀ Q ∈ S, ¬∃ b : ground n, U.P k = Q*b.val^2) ∧
      ∀ p, ¬period p → len p ^ 2 = U.P k → copy k p
    := isolate hn hne U len period copy (hcover.patterns hn hne).sparse S N L hL

/-- Select all labels successively and certify every competing cycle
with at most that many pieces. The only geometric input for isolation
consists of the individual word and frame data. Selection can impose an
arbitrary lower bound on every twist, and all are multiples of 2n. -/
theorem admissible_of_words {ι : Type*} [Fintype ι] (hn : 5 ≤ n) (hne : n ≠ 6)
    (hr : 3 ≤ Fintype.card ι) (U : ι → Target n) (length : ι → ℕ → ℝ)
    (len : P → ℝ) (period : P → Prop) (copy : ι → ℕ → P → Prop)
    (hcover : ∀ i, WordData (U i) len period (copy i)) (N : ι → ℕ)
    (hreal : ∀ i k, N i < k → 2*n ∣ k →
      Developed n (length i k) ∧ length i k ^ 2 = (U i).P k) :
    ∃ k : ι → ℕ, (∀ i, N i < k i ∧ 2*n ∣ k i) ∧
      (Pairwise fun i j => ¬ ∃ c : ground n,
        length i (k i) ^ 2 = length j (k j) ^ 2 * (c.val)^2) ∧
      ∀ {κ : Type} [Fintype κ] (p : κ → P) (geo : κ → κ → Bool → Prop),
        (∀ j, Developed n (len (p j))) →
        (∀ j, period (p j) → Fintype.card κ = 1) →
        (∀ j l sheet, geo j l sheet → Developed n (len (p j) + len (p l))) →
        (∑ i, length i (k i)) = (∑ j, len (p j)) → Fintype.card κ ≤ Fintype.card ι →
        Fintype.card κ = Fintype.card ι ∧ (∀ j, ¬period (p j)) ∧
        (∃! f : ι ≃ κ, ∀ i, len (p (f i)) = length i (k i) ∧ copy i (k i) (p (f i))) ∧
        (∀ j l, j ≠ l → ∀ sheet, ¬geo j l sheet) ∧
        (∀ σ : Equiv.Perm κ, (∀ j, len (p (σ j)) = len (p j)) → σ = 1) :=
  admissible hn hne hr U length len period copy (fun i => ((hcover i).patterns hn hne).sparse) N hreal

end Compression
end Polygon
