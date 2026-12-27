import Polygon.OrbitHexWaveSommerfeldPiMesh

/-! A closed chain with independent time labels at each site.
Expanding the common spatial resolution leaves the time list fixed. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Finset MeasureTheory
open scoped InnerProductSpace

variable {α β ι : Type} [Fintype α]

def labeled {n : ℕ} (l : Fin (n+1) → β) (w : Fin (n+1) → α) (i : Fin (n+1)) :=
  (l i,w i)

set_option maxHeartbeats 450000 in
theorem labeled_sum (T : β × α → Operators Ambient) (f : α → ℂ)
    (n : ℕ) (l : Fin (n+1) → β) :
    chain (fun a => ∑ j, f j • T (a,j)) (fun a => ∑ j, f j • T (a,j)) n l =
      ∑ w : Fin (n+1) → α, (∏ i, f (w i)) • chain T T n (labeled l w) := by
  induction n with
  | zero =>
    rw [chain]
    symm
    refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ ?_
    intro w
    rw [Fin.prod_univ_succ,chain]
    simp only [Finset.univ_eq_empty,Finset.prod_empty,mul_one]
    rfl
  | succ n ih =>
    rw [chain,ih,Finset.sum_mul,← (Fin.consEquiv (fun _ : Fin (n+1+1) => α)).sum_comp,
      Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have ht : Fin.tail (labeled l ((Fin.consEquiv (fun _ : Fin (n+1+1) => α)) (i,w))) =
        labeled (Fin.tail l) w := by
      ext1 k
      simp only [labeled,Fin.tail,Fin.consEquiv_apply,Fin.cons_succ]
    rw [smul_mul_assoc (f i) (T (l 0,i)),mul_smul_comm,smul_smul]
    conv_rhs => rw [chain,ht]
    conv_rhs => rw [Fin.prod_univ_succ]
    simp only [Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,labeled]

theorem labeled_trace {T : β × α → Operators Ambient} {J : β × α → SpatialKernel}
    (H : Kernels T J) (b : HilbertBasis ι ℂ Ambient) (f : α → ℂ)
    {n : ℕ} (hn : 1 ≤ n) (l : Fin (n+1) → β) :
    spatialTrace b (chain (fun a => ∑ j, f j • T (a,j)) (fun a => ∑ j, f j • T (a,j)) n l) =
      ∑ w : Fin (n+1) → α, (∏ i, f (w i)) * loop J J n (labeled l w) := by
  rw [labeled_sum T f n l]
  unfold spatialTrace
  simp_rw [_root_.sum_apply,inner_sum,_root_.smul_apply,inner_smul_right]
  rw [Summable.tsum_finsetSum]
  · refine Finset.sum_congr rfl fun w _ => ?_
    rw [tsum_mul_left,(H.hasSum H b hn (labeled l w)).tsum_eq]
  exact fun w _ => (H.hasSum H b hn (labeled l w)).summable.mul_left _

end Polygon.Hexagon.Packet.Spectral.Window

