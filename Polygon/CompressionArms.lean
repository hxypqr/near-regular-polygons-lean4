import Polygon.CompressionWords

/-! # Admissibility for transported chords

Start with a span-one or span-two chord. Rotate by 2θ, twist by −2nb,
undo the rotation, then apply k final twists. The target arithmetic,
its development and the choice of large inner and outer exponents are
proved together here.
-/

noncomputable section
namespace Polygon
namespace Compression
open Filter Real Unfolding

variable {n b r : ℕ} {P : Type*}

private theorem cw_two {θ x y : ℝ} (h : Word θ x y) :
    Word θ (x*cos (2*θ)+y*sin (2*θ)) (y*cos (2*θ)-x*sin (2*θ)) := by
  convert h.cw.cw using 1 <;> rw [two_mul θ,sin_add,cos_add] <;> ring

private theorem ccw_two {θ x y : ℝ} (h : Word θ x y) :
    Word θ (x*cos (2*θ)-y*sin (2*θ)) (y*cos (2*θ)+x*sin (2*θ)) := by
  convert h.ccw.ccw using 1 <;> rw [two_mul θ,sin_add,cos_add] <;> ring

theorem inner_word (n b : ℕ) :
    Word (Twist.angle n) (Twist.x n b) (Twist.y n b) := by
  have h : Word (Twist.angle n) (sin (2*Twist.angle n)) (cos (2*Twist.angle n)) := by
    simpa using cw_two (Word.base (θ := Twist.angle n))
  have h' := ccw_two (Word.twist (-(2*(n:ℤ)*b)) h)
  unfold Twist.x Twist.y Twist.B Twist.c
  push_cast at h'
  convert h' using 1
  · ring
  · linarith only [sin_sq_add_cos_sq (2*Twist.angle n)]

def Transported (r b : ℕ) (U : Target n) : Prop :=
  U.x = (u n r).val*Twist.x n b ∧ U.y.val = (u n r).val*Twist.y n b ∧ U.c = Twist.c n

theorem transported (hn : 5 ≤ n) (hne : n ≠ 6) (hr : r = 1 ∨ r = 2) :
    ∀ᶠ b in atTop, ∃ U : Target n, Transported r b U :=
  twist_targets hn hne (zero_lt_one.trans_le (at_least_one hn (j := r)
    (by omega) (by omega))) (u n r).property

def arm (n r b k : ℕ) := (u n r).val*sqrt ((Twist.x n b)^2 +
  (Twist.y n b + (k:ℝ)*Twist.c n*Twist.x n b)^2)

theorem Transported.realized (hn : 5 ≤ n) (hr : r = 1 ∨ r = 2)
    {U : Target n} (h : Transported r b U) (k : ℕ) :
    Developed n (arm n r b k) ∧ (arm n r b k)^2 = U.P k := by
  have hq : 0 < (u n r).val := zero_lt_one.trans_le (at_least_one hn (by omega) (by omega))
  have hx : Twist.x n b ≠ 0 := by
    intro he
    exact U.x_ne (by rw [h.1,he,mul_zero])
  have hv : Vertical (π/n) (u n r).val := by
    rw [u_val hn]
    simpa using (Vertical.chain (θ := π/n) {r} (fun _ => 1))
  have hw : Word (π/n) (Twist.x n b) (Twist.y n b + (k:ℝ)*Twist.c n*Twist.x n b) := by
    simpa only [Int.cast_natCast,Twist.angle,Twist.c] using Word.twist (k:ℤ) (inner_word n b)
  constructor
  · exact ⟨mul_pos hq (sqrt_pos_of_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx)
      (sq_nonneg _))),_,_,_,hv,hw,rfl⟩
  · rw [arm,mul_pow,sq_sqrt (by positivity),Target.P,Target.vert,h.1,h.2.1,h.2.2]
    ring

/-- For each label the inner twists may be restricted to any prescribed
cofinal set. The final twists are arbitrarily large multiples of 2n,
and the resulting labels are forced on every competing cycle. -/
theorem admissible_chords {ι : Type*} [Fintype ι] (hn : 5 ≤ n) (hne : n ≠ 6)
    (hcard : 3 ≤ Fintype.card ι) (span : ι → ℕ) (hs : ∀ i, span i = 1 ∨ span i = 2)
    (len : P → ℝ) (period : P → Prop) (copy : ι → ℕ → ℕ → P → Prop)
    (good : ι → ℕ → Prop) (hg : ∀ i, ∃ᶠ b in atTop, good i b)
    (hwords : ∀ i, ∀ᶠ b in atTop, ∀ U : Target n, Transported (span i) b U →
      WordData U len period (copy i b)) (N : ι → ℕ → ℕ) :
    ∃ b k : ι → ℕ, (∀ i, good i (b i) ∧ N i (b i) < k i ∧ 2*n ∣ k i) ∧
      (Pairwise fun i j => ¬ ∃ c : ground n,
        arm n (span i) (b i) (k i) ^ 2 = arm n (span j) (b j) (k j) ^ 2 * (c.val)^2) ∧
      ∀ {κ : Type} [Fintype κ] (p : κ → P) (geo : κ → κ → Bool → Prop),
        (∀ j, Developed n (len (p j))) →
        (∀ j, period (p j) → Fintype.card κ = 1) →
        (∀ j l sheet, geo j l sheet → Developed n (len (p j) + len (p l))) →
        (∑ i, arm n (span i) (b i) (k i)) = (∑ j, len (p j)) →
        Fintype.card κ ≤ Fintype.card ι →
        Fintype.card κ = Fintype.card ι ∧ (∀ j, ¬period (p j)) ∧
        (∃! f : ι ≃ κ, ∀ i, len (p (f i)) = arm n (span i) (b i) (k i) ∧
          copy i (b i) (k i) (p (f i))) ∧
        (∀ j l, j ≠ l → ∀ sheet, ¬geo j l sheet) ∧
        (∀ σ : Equiv.Perm κ, (∀ j, len (p (σ j)) = len (p j)) → σ = 1) := by
  have h (i : ι) : ∃ b : ℕ, ∃ U : Target n,
      good i b ∧ Transported (span i) b U ∧ WordData U len period (copy i b) := by
    obtain ⟨b,hb,⟨U,hU⟩,hw⟩ := ((hg i).and_eventually
      ((transported hn hne (hs i)).and (hwords i))).exists
    exact ⟨b,U,hb,hU,hw U hU⟩
  choose b U hb hU hw using h
  obtain ⟨k,hk,ht⟩ := admissible_of_words hn hne hcard U
    (fun i => arm n (span i) (b i)) len period (fun i => copy i (b i)) hw
    (fun i => N i (b i)) (fun i k _ _ => (hU i).realized hn (hs i) k)
  exact ⟨b,k,fun i => ⟨hb i,hk i⟩,ht⟩

end Compression
end Polygon
