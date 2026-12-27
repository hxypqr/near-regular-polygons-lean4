import Polygon.OrbitHexWaveSommerfeldAssembly

/-! # The product formula with a different scalar weight at each time cut -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Finset
open scoped InnerProductSpace
variable {α ι : Type} [Fintype α] (T Z : α → Operators Ambient)

def layers : (n : ℕ) → (Fin (n+1) → α → ℂ) → Operators Ambient
  | 0, f => ∑ i, f 0 i • Z i
  | n+1, f => (∑ i, f 0 i • T i) * layers n (Fin.tail f)

theorem layers_sum (n : ℕ) (f : Fin (n+1) → α → ℂ) :
    layers T Z n f =
      ∑ w : Fin (n+1) → α, (∏ i, f i (w i)) • chain T Z n w := by
  induction n with
  | zero =>
    rw [layers]
    symm
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ ?_
    intro w
    rw [Fin.prod_univ_succ,chain]
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    rfl
  | succ n ih =>
    rw [layers,ih,Finset.sum_mul,← (Fin.consEquiv (fun _ : Fin (n+1+1) => α)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have ht : Fin.tail ((Fin.consEquiv (fun _ : Fin (n+1+1) => α)) (i,w)) = w :=
      Fin.tail_cons (α:=fun _ : Fin (n+1+1) => α) i w
    rw [chain,ht,smul_mul_assoc,mul_smul_comm,smul_smul]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,Fin.tail]

theorem layers_trace {M : ℝ} (b : HilbertBasis ι ℂ Ambient)
    (n : ℕ) (f : Fin (n+1) → α → ℂ) (hs : ∀ w, TraceBound (chain T Z n w) M) :
    spatialTrace b (layers T Z n f) =
      ∑ w : Fin (n+1) → α, (∏ i, f i (w i)) * spatialTrace b (chain T Z n w) := by
  rw [layers_sum]
  unfold spatialTrace
  simp_rw [_root_.sum_apply,inner_sum,_root_.smul_apply,inner_smul_right]
  rw [Summable.tsum_finsetSum]
  · exact Finset.sum_congr rfl fun _ _ => tsum_mul_left
  exact fun w _ => ((hs w ι b).1.1).of_norm.mul_left _

end Polygon.Hexagon.Packet.Spectral.Window
