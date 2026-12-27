import Polygon.OrbitHexWaveMass

/-! A finite product of independently selected windows, including
the separate last factor responsible for the spectral test. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Finset

variable {α : Type} (T Z : α → Operators Ambient)

def chain : (n : ℕ) → (Fin (n+1) → α) → Operators Ambient
  | 0,w => Z (w 0)
  | n+1,w => T (w 0) * chain n (Fin.tail w)

theorem chain_sum [Fintype α] (n : ℕ) :
    ∑ w, chain T Z n w = (∑ i, T i)^n * (∑ i, Z i) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul]
    exact Fintype.sum_equiv (Equiv.funUnique (Fin 1) α) _ _ (fun _ => rfl)
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1+1) => α)).sum_comp (chain T Z (n+1)),
      Fintype.sum_prod_type]
    have ht (x : α) (w : Fin (n+1) → α) :
        Fin.tail ((Fin.consEquiv (fun _ : Fin (n+1+1) => α)) (x,w)) = w := by
      exact Fin.tail_cons (α:=fun _ : Fin (n+1+1) => α) x w
    simp only [chain,Fin.consEquiv_apply,Fin.cons_zero,ht,← mul_sum,ih]
    rw [← sum_mul,pow_succ',mul_assoc]

variable {T Z} {M N : ℝ}

theorem chain_bound (hM : 0 ≤ M) (ht : ∀ i, ‖T i‖ ≤ M) (hz : ∀ i, ‖Z i‖ ≤ N)
    (n : ℕ) (w : Fin (n+1) → α) : ‖chain T Z n w‖ ≤ M^n*N := by
  induction n with
  | zero => rw [chain,pow_zero,one_mul]; exact hz _
  | succ n ih =>
    rw [chain,pow_succ',mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul (ht _) (ih _) (norm_nonneg _) hM)

lemma chain_four (n : ℕ) (w : Fin (n+4+1) → α) :
    ∃ (i j k l : α) (r : Fin (n+1) → α),
      chain T Z (n+4) w = (T i * T j) * ((T k * T l) * chain T Z n r) := by
  refine ⟨w 0,Fin.tail w 0,Fin.tail (Fin.tail w) 0,Fin.tail (Fin.tail (Fin.tail w)) 0,
    Fin.tail (Fin.tail (Fin.tail (Fin.tail w))),?_⟩
  rw [chain,chain,chain,chain]
  simp only [mul_assoc]

end Polygon.Hexagon.Packet.Spectral.Window

