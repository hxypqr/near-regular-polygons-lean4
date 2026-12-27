import Polygon.CompressionBlocks

/-! # Compression of squared lengths

The quadratic form is the Euclidean norm square in the e, Re basis.
Uniform contraction gives a finite bound on the number of merged blocks
that can compete with a growing quadratic. A rational norm square forces
the first column to be vertical in the reduced direction.
-/

noncomputable section
namespace Polygon
namespace Compression

open Unfolding Finset Real Filter
open scoped Topology

variable {n : ℕ} {T : Contract n}

def Q (r s : ground n) := r^2 + u n 2*r*s + s^2

theorem Q_val (r s : ground n) :
    (Q r s).val = r.val^2 + (u n 2).val*r.val*s.val + s.val^2 := by
  change (ground n).subtype (Q r s) = _
  simp only [Q,map_add,map_mul,map_pow,Subfield.subtype_apply]

private theorem Q_aux (hn : 5 ≤ n) {w : ℝ} {r s : ground n}
    (hr : ‖T.σ r‖ ≤ w*r.val) (hs : ‖T.σ s‖ ≤ w*s.val) :
    ‖T.σ (Q r s)‖ ≤ (w*r.val)^2 + T.ρ*(u n 2).val*(w*r.val)*(w*s.val) + (w*s.val)^2 := by
  unfold Q
  rw [map_add,map_add,map_pow,map_pow,map_mul,map_mul]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hr 2
  · rw [norm_mul,norm_mul]
    have h := T.bound 2 le_rfl (by omega)
    exact mul_le_mul (mul_le_mul h hr (norm_nonneg _) ((norm_nonneg _).trans h))
      hs (norm_nonneg _) (mul_nonneg ((norm_nonneg _).trans h) ((norm_nonneg _).trans hr))
  · rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hs 2

theorem Q_bound (hn : 5 ≤ n) {w : ℝ} {r s : ground n}
    (hr : ‖T.σ r‖ ≤ w*r.val) (hs : ‖T.σ s‖ ≤ w*s.val) :
    ‖T.σ (Q r s)‖ ≤ w^2*(Q r s).val := by
  refine (Q_aux hn hr hs).trans ?_
  rw [Q_val]
  have hu := zero_le_one.trans (at_least_one hn (j := 2) (by omega) (by omega))
  have h := mul_le_of_le_one_left (mul_nonneg (mul_nonneg hu ((norm_nonneg _).trans hr))
    ((norm_nonneg _).trans hs)) T.lt_one.le
  linarith only [h]

theorem Q_strict (hn : 5 ≤ n) {r s : ground n}
    (hr : ‖T.σ r‖ ≤ 1*r.val) (hs : ‖T.σ s‖ ≤ 1*s.val) (hr' : 0 < r.val) (hs' : 0 < s.val) :
    ‖T.σ (Q r s)‖ < (Q r s).val := by
  refine lt_of_le_of_lt (Q_aux hn hr hs) ?_
  rw [Q_val]
  have hu := zero_lt_one.trans_le (at_least_one hn (j := 2) (by omega) (by omega))
  linarith only [mul_lt_of_lt_one_left (mul_pos (mul_pos hu hr') hs') T.lt_one]

def direction (l : List (Block n)) : ground n := Q (develop l 0 0) (develop l 1 0)

theorem direction_bound (T : Contract n) (hn : 5 ≤ n)
    (l : List (Block n)) (hl : l.IsChain compatible) :
    ‖T.σ (direction l)‖ ≤ T.η^(2*(l.length/4))*(direction l).val := by
  rw [mul_comm 2,pow_mul]
  exact Q_bound hn (word_bound T hn l hl 0 0) (word_bound T hn l hl 1 0)

theorem column (T : Contract n) (hn : 5 ≤ n) (l : List (Block n)) :
    (develop l 0 0 = 1 ∧ develop l 1 0 = 0) ∨
    (0 < (develop l 0 0).val ∧ 0 < (develop l 1 0).val) := by
  induction l with
  | nil => left; simp [develop]
  | cons a l ih =>
    have he (i : Fin 2) : develop (a::l) i 0 = a.matrix i 0 * develop l 0 0 +
        a.matrix i 1 * develop l 1 0 := by
      simp [develop,Matrix.mul_apply,Fin.sum_univ_two]
    rw [he,he]
    have hd (i) := zero_lt_one.trans_le (a.diag hn i)
    rcases ih with ⟨hr,hs⟩|⟨hr,hs⟩
    · rw [hr,hs,mul_one,mul_one,mul_zero,mul_zero,add_zero,add_zero]
      cases a with
      | middle k h h' =>
        right
        simp only [Block.matrix,Matrix.of_apply]
        exact ⟨zero_lt_one.trans_le (at_least_one hn (by omega) (by omega)),
          zero_lt_one.trans_le (at_least_one hn (by omega) (by omega))⟩
      | shear r t =>
        fin_cases r
        · left; simp [Block.matrix]
        · right
          constructor
          · exact hd 0
          · simpa [Block.matrix] using
              zero_lt_one.trans_le (strong_run T hn t).1
    · right
      simp only [Subfield.coe_add,Subfield.coe_mul]
      exact ⟨add_pos_of_pos_of_nonneg (mul_pos (hd 0) hr)
        (mul_nonneg (a.cell T hn 0 1).nonneg hs.le),
        add_pos_of_nonneg_of_pos (mul_nonneg (a.cell T hn 1 0).nonneg hr.le)
          (mul_pos (hd 1) hs)⟩

theorem standard (hn : 5 ≤ n) (hne : n ≠ 6) {l : List (Block n)}
    {q : ℚ} (hq : (direction l).val = q) :
    develop l 0 0 = 1 ∧ develop l 1 0 = 0 ∧ direction l = 1 := by
  obtain ⟨U⟩ := exists_contract hn hne
  rcases column U hn l with ⟨hr,hs⟩|⟨hr,hs⟩
  · exact ⟨hr,hs,by simp [direction,Q,hr,hs]⟩
  have h := Q_strict hn (trivial_bound U hn l 0 0) (trivial_bound U hn l 1 0) hr hs
  change ‖U.σ (direction l)‖ < (direction l).val at h
  have he : direction l = (q : ground n) := by
    apply Subtype.ext
    exact hq.trans (map_ratCast (ground n).subtype q).symm
  rw [hq,he,map_ratCast,← Complex.ofReal_ratCast,Complex.norm_real,Real.norm_eq_abs] at h
  exact False.elim (not_lt_of_ge (le_abs_self _) h)

/-- A straight chain after descent. Its scalar is an unrestricted
nonnegative integer combination of the elementary chords. -/
structure Chain (n : ℕ) where
  blocks : List (Block n)
  reduced : blocks.IsChain compatible
  indices : Finset ℕ
  valid : ∀ j ∈ indices, 1 ≤ j ∧ j < n
  mult : ℕ → ℕ

def Chain.scalar (p : Chain n) : ground n := ∑ j ∈ p.indices, p.mult j * u n j
def Chain.square (p : Chain n) : ground n := p.scalar^2 * direction p.blocks

theorem Chain.scalar_bound (T : Contract n) (hn : 5 ≤ n) (p : Chain n) :
    ‖T.σ p.scalar‖ ≤ p.scalar.val := by
  change ‖T.σ p.scalar‖ ≤ (ground n).subtype p.scalar
  rw [Chain.scalar,map_sum,map_sum]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,map_mul,map_natCast]
  exact mul_le_mul_of_nonneg_left (nonexpanding hn T.σ (p.valid j hj).1 (p.valid j hj).2)
    (Nat.cast_nonneg _)

theorem Chain.compression (T : Contract n) (hn : 5 ≤ n) (p : Chain n) :
    ‖T.σ p.square‖ ≤ T.η^(2*(p.blocks.length/4))*p.square.val := by
  change ‖T.σ p.square‖ ≤ _ * (ground n).subtype p.square
  rw [Chain.square,map_mul,map_pow,norm_mul,norm_pow,map_mul,map_pow]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (p.scalar_bound T hn) 2)
    (direction_bound T hn _ p.reduced) (norm_nonneg _) (sq_nonneg _)).trans_eq
      (by simp only [Subfield.subtype_apply]; ring)

def poly (A D C : ground n) (k : ℕ) := A*k^2 + D*k + C

theorem poly_val (A D C : ground n) (k : ℕ) :
    (poly A D C k).val = A.val*k^2 + D.val*k + C.val := by
  change (ground n).subtype (poly A D C k) = _
  simp only [poly,map_add,map_mul,map_pow,map_natCast,Subfield.subtype_apply]

theorem quadratic_lower (T : Contract n) {A : ground n} (hA : A ≠ 0) (D C : ground n) :
    ∀ᶠ k : ℕ in atTop, (‖T.σ A‖/2)*(k:ℝ)^2 ≤ ‖T.σ (poly A D C k)‖ := by
  have ha : 0 < ‖T.σ A‖ := norm_pos_iff.mpr ((map_ne_zero T.σ).mpr hA)
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
      ht.eventually (eventually_ge_atTop ((‖T.σ D‖+‖T.σ C‖)/(‖T.σ A‖/2)))]
    with k (hk : (1:ℝ) ≤ k) hd
  have hc := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (half_pos ha)).mp hd) (Nat.cast_nonneg (α := ℝ) k)
  have he : T.σ A*k^2 = T.σ (poly A D C k) - T.σ C - T.σ D*k := by
    simp only [poly,map_add,map_mul,map_pow,map_natCast,add_sub_cancel_right]
  have h := calc
    ‖T.σ A*(k:ℂ)^2‖ = ‖T.σ (poly A D C k) - T.σ C - T.σ D*k‖ := by rw [he]
    _ ≤ ‖T.σ (poly A D C k) - T.σ C‖ + ‖T.σ D*k‖ := norm_sub_le _ _
    _ ≤ ‖T.σ (poly A D C k)‖ + ‖T.σ C‖ + ‖T.σ D*k‖ :=
      add_le_add_left (norm_sub_le _ _) _
  rw [norm_mul,norm_pow,Complex.norm_natCast,norm_mul,Complex.norm_natCast] at h
  linarith only [hc,h,le_mul_of_one_le_right (norm_nonneg (T.σ C)) hk]

theorem quadratic_upper (A D C : ground n) {k : ℕ} (hk : (1:ℝ) ≤ k) :
    (poly A D C k).val ≤ (1+|A.val|+|D.val|+|C.val|)*(k:ℝ)^2 := by
  rw [poly_val]
  have hk' : (k:ℝ) ≤ (k:ℝ)^2 := by nlinarith
  linarith only [sq_nonneg (k:ℝ),mul_le_mul_of_nonneg_right (le_abs_self A.val) (sq_nonneg (k:ℝ)),
    mul_le_mul (le_abs_self D.val) hk' (Nat.cast_nonneg _) (abs_nonneg D.val),
    (le_abs_self C.val).trans (le_mul_of_one_le_right (abs_nonneg C.val) (hk.trans hk'))]

/-- All competing chains for sufficiently large k lie in a bounded
number of blocks. The bound is uniform over all choices of runs. -/
theorem bounded_blocks (hn : 5 ≤ n) (hne : n ≠ 6) {A : ground n}
    (hA : A ≠ 0) (D C : ground n) :
    ∃ m : ℕ, ∀ᶠ k : ℕ in atTop, ∀ p : Chain n, p.square = poly A D C k →
      p.blocks.length ≤ m := by
  obtain ⟨U⟩ := exists_contract hn hne
  let M := 1+|A.val|+|D.val|+|C.val|
  have hp : 0 < M := by unfold M; positivity
  have ha : 0 < ‖U.σ A‖ := norm_pos_iff.mpr ((map_ne_zero U.σ).mpr hA)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one U.η_pos.le U.η_lt).mul_const M
  rw [zero_mul] at ht
  obtain ⟨m,hm⟩ := (ht.eventually (gt_mem_nhds (half_pos ha))).exists
  change U.η^m*M < ‖U.σ A‖/2 at hm
  refine ⟨4*m,?_⟩
  filter_upwards [quadratic_lower U hA D C,eventually_ge_atTop 1] with k hlo hk
  intro p he
  by_contra! hbig
  have hσ := p.compression U hn
  rw [he] at hσ
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hw := pow_le_pow_of_le_one U.η_pos.le U.η_lt.le
    (show m ≤ 2*(p.blocks.length/4) by omega)
  have hh := mul_le_mul_of_nonneg_right hw hp.le
  have hm' := mul_lt_mul_of_pos_right (lt_of_le_of_lt hh hm)
    (show 0 < (k:ℝ)^2 by positivity)
  have hhi := mul_le_mul_of_nonneg_left (quadratic_upper A D C hk')
    (pow_nonneg U.η_pos.le (2*(p.blocks.length/4)))
  unfold M at hm'
  linarith only [hlo,hσ,hhi,hm']

end Compression
end Polygon
