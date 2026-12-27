import Polygon.OrbitSquareEffectiveLoads
import Polygon.OrbitSquareEffectiveDirect

/-! The second-order matrix on a square doublet. All terms are the actual
Dirichlet forms with the reduced weak solutions as their arguments. -/

noncomputable section
namespace Polygon.Square.Domain
open Tail.Physical
open scoped RealInnerProductSpace Matrix

set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 750000

variable {R : Body} {m n i j : ℕ}

def responseUV (hR : Regular 4 R) (m n : ℕ) (u v : ℝ) : H R :=
  u • response hR m n + v • responseY hR m n

theorem responseUV_weak (hR : Regular 4 R) (hs : Selected m n ∨ Selected n m)
    (u v : ℝ) (G : H R) :
    ⟪responseUV hR m n u v,G⟫ - Frequency m n *
        ⟪embed R (responseUV hR m n u v),embed R G⟫ =
      -firstForm u v (Frequency m n) (mode hR m n) G := by
  simp only [responseUV, map_add,map_smul,inner_add_left,real_inner_smul_left]
  have hlin : ⟪u • response hR m n + v • responseY hR m n, G⟫ =
      u * ⟪response hR m n,G⟫ + v * ⟪responseY hR m n,G⟫ := by
    change ⟪u • (response hR m n).val.val + v • (responseY hR m n).val.val,G.val.val⟫ =
      u * ⟪(response hR m n).val.val,G.val.val⟫ + v * ⟪(responseY hR m n).val.val,G.val.val⟫
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
  rw [hlin]
  rw [show firstForm u v (Frequency m n) (mode hR m n) G =
      u * sourceLoad R m n G + v * swapLoad R n m G from firstForm_mode hR m n u v G]
  linear_combination u * response_weak hR hs G + v * responseY_weak hR hs G

def effective (hR : Regular 4 R) (m n i j : ℕ) (u v : ℝ) : ℝ :=
  direct u v (mode hR m n) (mode hR i j) +
    firstForm u v (Frequency m n) (mode hR i j) (responseUV hR m n u v)

lemma effective_expand (hR : Regular 4 R) (he : Frequency m n = Frequency i j) (u v : ℝ) :
    effective hR m n i j u v =
    u^2 * (direct 1 0 (mode hR m n) (mode hR i j) + sourceLoad R i j (response hR m n)) +
    u*v * (mixed (mode hR m n) (mode hR i j) +
      (swapLoad R j i (response hR m n) + sourceLoad R i j (responseY hR m n))) +
    v^2 * (direct 0 1 (mode hR m n) (mode hR i j) + swapLoad R j i (responseY hR m n)) := by
  rw [effective,he,Frequency,energy,firstForm_mode,direct_expansion]
  simp only [responseUV,map_add,map_smul,smul_eq_mul]
  ring

lemma effective_symmetry (hR : Regular 4 R) (he : Frequency m n = Frequency i j)
    (u v : ℝ) :
    effective hR m n i j u v = effective hR i j m n u v := by
  have ht (a b c d : ℕ) (h : Frequency a b = Frequency c d) (w : H R) :
      firstForm u v (Frequency a b) (mode hR c d) w =
        u * sourceLoad R c d w + v * swapLoad R d c w := by
    rw [h,Frequency,energy,firstForm_mode]
  rw [effective,effective,direct_comm,ht _ _ _ _ he,ht _ _ _ _ he.symm]
  simp only [responseUV,map_add,map_smul,smul_eq_mul,response,responseY]
  rw [reduced_symmetry hR (sourceLoad R m n) (sourceLoad R i j) he,
    reduced_symmetry hR (swapLoad R n m) (sourceLoad R i j) he,
    reduced_symmetry hR (sourceLoad R m n) (swapLoad R j i) he,
    reduced_symmetry hR (swapLoad R n m) (swapLoad R j i) he]
  ring

lemma effective_diag (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (u v : ℝ) :
    effective hR m n m n u v = u^2 * Kdiag m n + v^2 * Kdiag n m := by
  rw [effective_expand hR rfl,mixed_diag_zero, response_mixed_zero hR hm hn hm hn rfl,
    responseY_mixed_zero hR hm hn hm hn rfl,direct_exchange,
    response_exchange hR hm hn hm hn, ← diagonal_eq hR hm hn,← diagonal_eq hR hn hm]
  unfold diagonal
  ring

theorem effective_half (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (u v : ℝ) :
    (effective hR m n m n u v - effective hR n m n m u v)/2 =
      (u^2-v^2) * splittingL m n := by
  rw [effective_diag hR hm hn, effective_diag hR hn hm, splittingL]
  ring

def evenCoupling (hR : Regular 4 R) (m n : ℕ) :=
  direct 1 0 (mode hR m n) (mode hR n m) + sourceLoad R n m (response hR m n)

lemma effective_cross (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n) (u v : ℝ) :
    effective hR m n n m u v =
      (u^2+v^2) * evenCoupling hR m n + u*v * coupling hR m n := by
  have hh : sourceLoad R m n (response hR n m) = sourceLoad R n m (response hR m n) :=
    reduced_symmetry hR _ _ (freq_swap m n)
  rw [effective_expand hR (freq_swap n m),direct_exchange,direct_comm 1 0 (mode hR n m),
    response_exchange hR hm hn hn hm,hh,evenCoupling,coupling]
  ring

theorem effective_odd (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (ho : Odd (m+n)) (u v : ℝ) :
    effective hR m n n m u v = u*v * Kmixed m n := by
  have hp : m%2 ≠ n%2 := by rw [Nat.odd_iff] at ho; omega
  rw [effective_cross hR hm hn,coupling_eq hR hm hn ho,evenCoupling,
    direct_vanish hR hm hn (fun he => hp (by rw [he])),response_vanish hR hm hn hn hm hp]
  ring

theorem effective_even (hR : Regular 4 R) (hm : 0 < m) (hn : 0 < n)
    (he : Even (m+n)) (u v : ℝ) :
    effective hR m n n m u v = (u^2+v^2) * evenCoupling hR m n := by
  have hp : m%2 = n%2 := by rw [Nat.even_iff] at he; omega
  rw [effective_cross hR hm hn,coupling,mixed_even_zero hR he,
    response_mixed_zero hR hm hn hn hm hp,responseY_mixed_zero hR hm hn hn hm hp]
  ring

end Polygon.Square.Domain
