import Polygon.OrbitSquareSecond

/-! Selection rules and interchange of axes for the reduced inverse.
The summation comes from the convergent energy-space series. -/

noncomputable section
namespace Polygon.Square.Domain
open Tail.Physical
variable {R : Body} {m n i j : ℕ}

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
lemma reduced_symmetry (hR : Regular 4 R) (L G : H R →L[ℝ] ℝ)
    (he : Frequency m n = Frequency i j) :
    G (-(physical hR).reduced m n L) = L (-(physical hR).reduced i j G) := by
  simp only [map_neg]
  rw [← ((physical hR).reduced_eval m n L G).tsum_eq,
    ← ((physical hR).reduced_eval i j G L).tsum_eq,he]
  congr 1
  apply tsum_congr
  intro k
  rw [mul_comm]

private lemma eval_zero (hR : Regular 4 R) (m n : ℕ) (L G : H R →L[ℝ] ℝ)
    (h : ∀ k : Mode, L (mode hR (k.1+1) (k.2+1)) * G (mode hR (k.1+1) (k.2+1)) = 0) :
    G (-(physical hR).reduced m n L) = 0 := by
  have hs := (physical hR).reduced_eval m n L G
  rw [map_neg,← hs.tsum_eq]
  have he (k : Mode) : L ((physical hR).sine k) * G ((physical hR).sine k) = 0 := h k
  simp only [he, zero_div, tsum_zero, neg_zero]

set_option synthInstance.maxHeartbeats 120000 in
set_option maxHeartbeats 600000 in
lemma response_exchange (hR : Regular 4 R)
    (hm : 0 < m) (hn : 0 < n) (hi : 0 < i) (hj : 0 < j) :
    swapLoad R j i (responseY hR m n) = sourceLoad R j i (response hR n m) := by
  have h₁ := ((physical hR).reduced_eval m n (swapLoad R n m) (swapLoad R j i)).tsum_eq
  have h₂ := ((physical hR).reduced_eval n m (sourceLoad R n m) (sourceLoad R j i)).tsum_eq
  simp only [responseY,response,map_neg]
  rw [← h₁,← h₂]
  congr 1
  let f (k : Mode) := modeCoeff n m k * modeCoeff j i k / (level k - Frequency n m)
  have hx (k : Mode) : sourceLoad R n m ((physical hR).sine k) = modeCoeff n m k :=
    sourceLoad_mode hR hn hm k
  have hx' (k : Mode) : sourceLoad R j i ((physical hR).sine k) = modeCoeff j i k :=
    sourceLoad_mode hR hj hi k
  have hy (k : Mode) : swapLoad R n m ((physical hR).sine k) = modeCoeff n m k.swap :=
    swapLoad_mode hR hn hm k
  have hy' (k : Mode) : swapLoad R j i ((physical hR).sine k) = modeCoeff j i k.swap :=
    swapLoad_mode hR hj hi k
  simp only [hx,hx',hy,hy']
  refine Eq.trans ?_ ((Equiv.prodComm ℕ ℕ).tsum_eq f)
  apply tsum_congr
  intro k
  change _ = f k.swap
  unfold f
  rw [level_swap, freq_swap m n]

private lemma coeff_x {k : Mode} (h : modeCoeff m n k ≠ 0) : (k.1+1)%2 = m%2 := by
  by_contra hn
  apply h
  rw [modeCoeff, firstVariation, if_pos (Or.inl hn)]

private lemma coeff_y {k : Mode} (h : modeCoeff m n k ≠ 0) : (k.2+1)%2 ≠ n%2 := by
  intro hn
  apply h
  rw [modeCoeff, firstVariation, if_pos (Or.inr hn)]

lemma response_vanish (hR : Regular 4 R)
    (hm : 0 < m) (hn : 0 < n) (hi : 0 < i) (hj : 0 < j)
    (hp : m%2 ≠ i%2) : sourceLoad R i j (response hR m n) = 0 := by
  apply eval_zero
  intro k
  rw [sourceLoad_mode hR hm hn k,sourceLoad_mode hR hi hj k]
  by_contra h
  exact hp ((coeff_x (left_ne_zero_of_mul h)).symm.trans (coeff_x (right_ne_zero_of_mul h)))

lemma response_mixed_zero (hR : Regular 4 R)
    (hm : 0 < m) (hn : 0 < n) (hi : 0 < i) (hj : 0 < j)
    (hp : m%2 = i%2) : swapLoad R j i (response hR m n) = 0 := by
  apply eval_zero
  intro k
  rw [sourceLoad_mode hR hm hn k,swapLoad_mode hR hj hi k]
  by_contra h
  exact (coeff_y (right_ne_zero_of_mul h)) ((coeff_x (left_ne_zero_of_mul h)).trans hp)

lemma responseY_mixed_zero (hR : Regular 4 R)
    (hm : 0 < m) (hn : 0 < n) (hi : 0 < i) (hj : 0 < j)
    (hp : m%2 = i%2) : sourceLoad R i j (responseY hR m n) = 0 := by
  apply eval_zero
  intro k
  rw [swapLoad_mode hR hn hm k,sourceLoad_mode hR hi hj k]
  by_contra h
  exact (coeff_y (left_ne_zero_of_mul h)) ((coeff_x (right_ne_zero_of_mul h)).trans hp.symm)

end Polygon.Square.Domain
