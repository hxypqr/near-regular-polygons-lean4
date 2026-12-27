import Polygon.Twist

/-! # A contracting conjugate for the chord lengths

Instead of specifying a cyclotomic automorphism by a reduced residue,
move the irrational third chord in an algebraic closure. The identity
qⱼ² = q₁ + q₃ + ⋯ + q₂ⱼ₋₁ gives the bound on every conjugate by a
maximum-ratio argument. The first two summands make the bound strict
for the chosen embedding. This also works for complex embeddings.
-/

noncomputable section
namespace Polygon
namespace Compression

open Real Finset Unfolding

variable {n j : ℕ}

def u (n j : ℕ) : ground n :=
  if h : 3 ≤ n then ⟨chord (π/n) j,chord_mem (cos_mem n) (sin_pos h).ne' j⟩ else 0

theorem u_val (hn : 5 ≤ n) (j : ℕ) : (u n j).val = chord (π/n) j := by
  rw [u,dif_pos (by omega : 3 ≤ n)]

theorem u_one (hn : 5 ≤ n) : u n 1 = 1 := by
  apply Subtype.ext
  rw [u_val hn]
  simp [chord,(sin_pos (n := n) (by omega)).ne']

theorem u_two (hn : 5 ≤ n) : (u n 2).val = 2*cos (π/n) := by
  rw [u_val hn,show 2 = 0+2 by rfl, chord_succ]
  simp [chord,(sin_pos (n := n) (by omega)).ne']

theorem u_three (hn : 5 ≤ n) : (u n 3).val = 2*cos (2*(π/n))+1 := by
  rw [u_val hn,show 3 = 1+2 by rfl,chord_succ,← u_val hn,← u_val hn,u_two hn,u_one hn,
    Real.cos_two_mul]
  change 2*cos (π/n)*(2*cos (π/n))-1 = _
  ring

theorem reflect (hn : 5 ≤ n) (hj : j ≤ n) : u n (n-j) = u n j := by
  apply Subtype.ext
  rw [u_val hn,u_val hn,chord,chord,Nat.cast_sub hj,sub_mul,
    mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),Real.sin_pi_sub]

theorem at_least_one (hn : 5 ≤ n) (hj : 1 ≤ j) (hj' : j < n) : 1 ≤ (u n j).val := by
  have h (k : ℕ) (hk : 1 ≤ k) (hk' : 2*k ≤ n) : 1 ≤ (u n k).val := by
    rw [u_val hn,chord,one_le_div (sin_pos (by omega))]
    have hπ := Real.pi_pos
    apply Real.sin_le_sin_of_le_of_le_pi_div_two
    · exact le_trans (by linarith : -(π/2) ≤ 0) (by positivity)
    · rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
      have h' : (2:ℝ)*k ≤ n := by exact_mod_cast hk'
      linarith only [mul_le_mul_of_nonneg_right h' hπ.le]
    · exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hk)
  rcases le_total (2*j) n with he|he
  · exact h _ hj he
  rw [← reflect hn hj'.le]
  exact h _ (by omega) (by omega)

theorem square_step (hn : 5 ≤ n) (j : ℕ) :
    (u n (j+1))^2 = (u n j)^2 + u n (2*j+1) := by
  apply Subtype.ext
  change (u n (j+1)).val^2 = (u n j).val^2 + (u n (2*j+1)).val
  rw [u_val hn,u_val hn,u_val hn,chord,chord,chord]
  push_cast
  let t := π/n
  have hs : sin t ≠ 0 := (sin_pos (by omega)).ne'
  change (sin (((j:ℝ)+1)*t)/sin t)^2 = (sin (j*t)/sin t)^2+sin ((2*(j:ℝ)+1)*t)/sin t
  rw [add_mul,one_mul,sin_add,add_mul,one_mul,mul_assoc,sin_add,sin_two_mul,cos_two_mul]
  field_simp
  linear_combination sin (j*t)^2*(Real.sin_sq_add_cos_sq t) -
    sin t ^ 2 * (Real.sin_sq_add_cos_sq (j*t))

theorem square_sum (hn : 5 ≤ n) (j : ℕ) :
    u n j ^ 2 = ∑ k ∈ range j, u n (2*k+1) := by
  induction j with
  | zero =>
    have h : u n 0 = 0 := Subtype.ext (by rw [u_val hn]; simp [chord])
    simp [h]
  | succ j ih => rw [square_step hn,ih,sum_range_succ]

theorem third_irrational (hn : 5 ≤ n) (hne : n ≠ 6) : Irrational (u n 3).val := by
  rw [u_three hn]
  rintro ⟨q,hq⟩
  apply Twist.irrational_cosine hn hne
  refine ⟨(q-1)/2,?_⟩
  push_cast
  unfold Twist.angle
  linarith

theorem ground_alg (n : ℕ) :
    ground n ≤ (algebraicClosure ℚ ℂ).toSubfield.comap Complex.ofRealHom := by
  apply Subfield.closure_le.mpr
  rintro _ (rfl : _ = 2*cos (π/n))
  change (↑(2*cos (π/n)):ℂ) ∈ algebraicClosure ℚ ℂ
  have ha : IsIntegral ℤ (2*cos (π/n)) := by
    simpa [div_eq_mul_inv,mul_comm] using isIntegral_two_mul_cos_rat_mul_pi (1/(n:ℚ))
  exact mem_algebraicClosure_iff.mpr (ha.tower_top (A := ℚ)).isAlgebraic.algebraMap


private theorem move {F A : Type} [Field F] [CharZero F] [Field A] [Algebra F ℂ]
    (g : A →+* algebraicClosure F ℂ) (x : A)
    (h : ∀ q : F, (algebraMap F ℂ) q ≠ (g x).val) :
    ∃ σ : A →+* ℂ, σ x ≠ (g x).val := by
  by_contra! hh
  have hf : g x ∈ (⊥ : IntermediateField F (algebraicClosure F ℂ)) := by
    apply (InfiniteGalois.mem_bot_iff_fixed _).mpr
    intro σ
    exact Subtype.ext (hh ((algebraicClosure F ℂ).val.toRingHom.comp
      (σ.toRingEquiv.toRingHom.comp g)))
  obtain ⟨q,hq⟩ := IntermediateField.mem_bot.mp hf
  exact h q (congrArg Subtype.val hq)

theorem moved_embedding (hn : 5 ≤ n) (hne : n ≠ 6) :
    ∃ σ : ground n →+* ℂ, σ (u n 3) ≠ ((u n 3).val:ℂ) := by
  let g : ground n →+* algebraicClosure ℚ ℂ :=
    (Complex.ofRealHom.comp (ground n).subtype).codRestrict
      (algebraicClosure ℚ ℂ) fun a => ground_alg n a.property
  apply move g (u n 3)
  intro q h
  apply third_irrational hn hne
  refine ⟨q,Complex.ofReal_injective ?_⟩
  rw [Complex.ofReal_ratCast]
  exact (show (q:ℂ) = algebraMap ℚ ℂ q by simp).trans h

private theorem strict_add {z : ℂ} {r : ℝ} (h : ‖z‖ ≤ r) (hne : z ≠ (r:ℂ)) :
    ‖1+z‖ < 1+r := by
  have hsq : z.re*z.re + z.im*z.im ≤ r^2 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm]
    exact pow_le_pow_left₀ (norm_nonneg _) h 2
  have hr : z.re < r := by
    apply lt_of_le_of_ne (z.re_le_norm.trans h)
    intro he
    apply hne
    apply Complex.ext
    · exact he
    · rw [Complex.ofReal_im]
      nlinarith [congrArg (fun a => a^2) he]
  have he : ‖1+z‖^2 < (1+r)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [Complex.add_re,Complex.add_im,Complex.one_re,Complex.one_im]
    nlinarith
  nlinarith [norm_nonneg z,norm_nonneg (1+z)]

variable {σ : ground n →+* ℂ}

private theorem half_bound (hn : 5 ≤ n) {r : ℝ}
    (h : ∀ k, 1 ≤ k → k < n → ‖σ (u n k)‖ ≤ r*(u n k).val)
    (hj : 2*j ≤ n) : ‖σ (u n j)‖^2 ≤ r*(u n j).val^2 := by
  induction j with
  | zero =>
    have h₀ : u n 0 = 0 := Subtype.ext (by rw [u_val hn]; simp [chord])
    simp [h₀]
  | succ j ih =>
    have hs := square_step hn j
    have hσ := congrArg σ hs
    rw [map_pow,map_add,map_pow] at hσ
    have ht := congrArg (ground n).subtype hs
    rw [map_pow,map_add,map_pow] at ht
    change ‖σ (u n (j+1))‖^2 ≤ r*((ground n).subtype (u n (j+1)))^2
    rw [← norm_pow,hσ,ht,mul_add]
    exact (norm_add_le _ _).trans (add_le_add (by rw [norm_pow]; exact ih (by omega))
      (h _ (by omega) (by omega)))

/-- No embedding increases a chord. Take the largest ratio over the
finite list and compare its square with the ratio itself. -/
theorem nonexpanding (hn : 5 ≤ n) (σ : ground n →+* ℂ) (hj : 1 ≤ j) (hj' : j < n) :
    ‖σ (u n j)‖ ≤ (u n j).val := by
  let r := fun k => ‖σ (u n k)‖ / (u n k).val
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Icc 1 (n-1)) r
    ⟨1,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨hm,hm'⟩ := Finset.mem_Icc.mp hm
  have h (k : ℕ) (hk : 1 ≤ k) (hk' : k < n) :
      ‖σ (u n k)‖ ≤ r m * (u n k).val :=
    (div_le_iff₀ (zero_lt_one.trans_le (at_least_one hn hk hk'))).mp
      (hmax k (Finset.mem_Icc.mpr ⟨hk,by omega⟩))
  have hm₀ := zero_lt_one.trans_le (at_least_one hn hm (by omega : m < n))
  have hsq : ‖σ (u n m)‖^2 ≤ r m*(u n m).val^2 := by
    rcases le_total (2*m) n with h'|h'
    · exact half_bound hn h h'
    rw [← reflect hn (by omega : m ≤ n)]
    exact half_bound hn h (by omega)
  have hr : r m ≤ 1 := by
    rw [show r m * (u n m).val^2 = ‖σ (u n m)‖ * (u n m).val by unfold r; field_simp] at hsq
    unfold r
    rw [div_le_iff₀ hm₀,one_mul]
    nlinarith [norm_nonneg (σ (u n m))]
  exact (h _ hj hj').trans (mul_le_of_le_one_left
    (zero_le_one.trans (at_least_one hn hj hj')) hr)

private theorem strict_half (hn : 5 ≤ n) (hm : σ (u n 3) ≠ ((u n 3).val:ℂ))
    (hj : 2*(j+2) ≤ n) : ‖σ (u n (j+2))‖^2 < (u n (j+2)).val^2 := by
  induction j with
  | zero =>
    have hs : (u n 2)^2 = 1 + u n 3 := by
      simpa [u_one hn] using square_step hn 1
    have hσ := congrArg σ hs
    have ht := congrArg (ground n).subtype hs
    rw [map_pow,map_add,map_one] at ht hσ
    change ‖σ (u n 2)‖^2 < ((ground n).subtype (u n 2))^2
    rw [← norm_pow,hσ,ht]
    exact strict_add (nonexpanding hn σ (by norm_num) (by omega)) hm
  | succ j ih =>
    have hs := square_step hn (j+2)
    have hσ := congrArg σ hs
    have ht := congrArg (ground n).subtype hs
    rw [map_pow,map_add,map_pow] at ht hσ
    change ‖σ (u n (j+2+1))‖^2 < ((ground n).subtype (u n (j+2+1)))^2
    rw [← norm_pow,hσ,ht]
    refine lt_of_le_of_lt (norm_add_le _ _) (add_lt_add_of_lt_of_le ?_
      (nonexpanding hn σ (by omega) (by omega)))
    rw [norm_pow]
    exact ih (by omega)

theorem contracting (hn : 5 ≤ n) (hm : σ (u n 3) ≠ ((u n 3).val:ℂ))
    (hj : 2 ≤ j) (hj' : j ≤ n-2) : ‖σ (u n j)‖ < (u n j).val := by
  have h (k) (hk : 2 ≤ k) (hk' : 2*k ≤ n) : ‖σ (u n k)‖ < (u n k).val := by
    have hs := strict_half hn hm (j := k-2) (by omega)
    rw [Nat.sub_add_cancel hk] at hs
    nlinarith [norm_nonneg (σ (u n k)),at_least_one hn (j := k) (by omega) (by omega)]
  rcases le_total (2*j) n with he|he
  · exact h _ hj he
  rw [← reflect hn (by omega : j ≤ n)]
  exact h _ (by omega) (by omega)

structure Contract (n : ℕ) where
  σ : ground n →+* ℂ
  ρ : ℝ
  nonneg : 0 ≤ ρ
  lt_one : ρ < 1
  bound : ∀ j, 2 ≤ j → j ≤ n-2 → ‖σ (u n j)‖ ≤ ρ*(u n j).val

theorem exists_contract (hn : 5 ≤ n) (hne : n ≠ 6) : Nonempty (Contract n) := by
  obtain ⟨σ,hσ⟩ := moved_embedding hn hne
  let r := fun k => ‖σ (u n k)‖ / (u n k).val
  obtain ⟨m,hm,hmax⟩ := Finset.exists_max_image (Finset.Icc 2 (n-2)) r
    ⟨2,Finset.mem_Icc.mpr ⟨le_rfl,by omega⟩⟩
  obtain ⟨hm,hm'⟩ := Finset.mem_Icc.mp hm
  have hp := zero_lt_one.trans_le (at_least_one hn (j := m) (by omega) (by omega))
  refine ⟨σ,r m,div_nonneg (norm_nonneg _) hp.le,?_,?_⟩
  · exact (div_lt_one hp).mpr (contracting hn hσ hm hm')
  · intro j hj hj'
    have hj₀ := zero_lt_one.trans_le (at_least_one hn (j := j) (by omega) (by omega))
    exact (div_le_iff₀ hj₀).mp (hmax _ (Finset.mem_Icc.mpr ⟨hj,hj'⟩))

end Compression
end Polygon
