import Polygon.OrbitSquareDomainFirst

/-! The first-order mass and energy pencil vanish within each swapped doublet. -/

noncomputable section
namespace Polygon.Square.Domain
open Real MeasureTheory Set Tail.Physical

variable {R : Body} {m n i j : ℕ}

lemma firstForm_comm (u v Λ : ℝ) (F G : H R) :
    firstForm u v Λ F G = firstForm u v Λ G F := by
  apply integral_congr_ae
  filter_upwards with p
  dsimp only
  ring

lemma X_neg (p : Plane) : X (-p) = 1 - X p := by
  rw [X, X, map_neg]
  ring

lemma Y_neg (p : Plane) : Y (-p) = 1 - Y p := by
  rw [Y, Y, map_neg]
  ring

lemma wave_neg (m n : ℕ) (p : Plane) : wave m n (-p) = (-1:ℝ)^(m+n) * wave m n p := by
  rw [wave, wave, X_neg, Y_neg, mul_sub, mul_sub (n*π),mul_one,mul_one,
    sin_nat_mul_pi_sub,sin_nat_mul_pi_sub,pow_add]
  ring

lemma density_neg (u v : ℝ) (p : Plane) : density u v (-p) = -density u v p := by
  unfold density Sine.center
  rw [Y_neg,X_neg]
  ring

lemma neg_preimage (hR : Regular 4 R) : (fun p : Plane => -p) ⁻¹' R.pts = R.pts := by
  ext p
  simp only [mem_preimage,mem_iff hR,X_neg,Y_neg,mem_Icc]
  constructor <;> rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩ <;> exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

def firstMass (u v : ℝ) (F G : H R) : ℝ :=
  ∫ p in R.pts, density u v p * embed R F p * embed R G p

lemma odd_integral_zero (hR : Regular 4 R) (f : Plane → ℝ) (hf : ∀ p, f (-p) = -f p) :
    (∫ p in R.pts, f p) = 0 := by
  rw [← integral_indicator R.compact.measurableSet]
  have he (p : Plane) : R.pts.indicator f (-p) = -R.pts.indicator f p := by
    have h : -p ∈ R.pts ↔ p ∈ R.pts := Set.ext_iff.mp (neg_preimage hR) p
    by_cases hp : p ∈ R.pts
    · rw [indicator_of_mem (h.mpr hp),indicator_of_mem hp,hf]
    rw [indicator_of_notMem (mt h.mp hp),indicator_of_notMem hp,neg_zero]
  have hi := integral_neg_eq_self (R.pts.indicator f) volume
  simp_rw [he,integral_neg] at hi
  linarith only [hi]

theorem firstMass_zero (hR : Regular 4 R) (u v : ℝ) (h : (m+n)%2 = (i+j)%2) :
    firstMass u v (mode hR m n) (mode hR i j) = 0 := by
  have he : firstMass u v (mode hR m n) (mode hR i j) =
      ∫ p in R.pts, density u v p * wave m n p * wave i j p := by
    apply integral_congr_ae
    filter_upwards [(mode_embed hR m n).filter_mono (ae_mono Measure.restrict_le_self),
      (mode_embed hR i j).filter_mono (ae_mono Measure.restrict_le_self),
      ae_restrict_mem R.compact.measurableSet] with p hp hp' hq
    rw [hp,hp',indicator_of_mem hq,indicator_of_mem hq]
  rw [he]
  apply odd_integral_zero hR
  intro p
  have heq (a : ℕ) : (-1:ℝ)^a = (-1:ℝ)^(a%2) := by
    calc
      _ = (-1:ℝ)^(a%2 + 2*(a/2)) := congrArg (fun n : ℕ => (-1:ℝ)^n) (Nat.mod_add_div a 2).symm
      _ = _ := by rw [pow_add, pow_mul]; norm_num
  rw [density_neg,wave_neg,wave_neg,heq (m+n),h,← heq (i+j)]
  have hs : ((-1:ℝ)^(i+j))^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  linear_combination -(density u v p * wave m n p * wave i j p) * hs

theorem firstForm_zero (hR : Regular 4 R) (u v : ℝ) (hm : 0 < m) (hn : 0 < n)
    (hi : 0 < i) (hj : 0 < j) (h : (m+n)%2 = (i+j)%2) :
    firstForm u v (π^2 * ((m:ℝ)^2 + (n:ℝ)^2)) (mode hR m n) (mode hR i j) = 0 := by
  rw [firstForm_mode,sourceLoad_first hR hm hn hi,swapLoad_first hR hn hm i hj]
  unfold firstVariation
  rw [if_pos (show i%2 ≠ m%2 ∨ j%2 = n%2 by omega),
    if_pos (show j%2 ≠ n%2 ∨ i%2 = m%2 by omega),mul_zero,mul_zero,zero_add]

end Polygon.Square.Domain
