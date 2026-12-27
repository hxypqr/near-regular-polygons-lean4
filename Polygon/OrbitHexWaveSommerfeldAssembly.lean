import Polygon.OrbitHexWaveSommerfeldCyclic
import Polygon.OrbitHexWaveSommerfeldChain

/-! Absolute convergence of each individual word of the partition,
and exact reconstruction after summing the spatial traces. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Finset
open scoped InnerProductSpace

variable {A : Operators Ambient} {M N P : ℝ}
    {α ι : Type} {T Z : α → Operators Ambient}

def TraceBound (A : Operators Ambient) (M : ℝ) : Prop :=
  ∀ (ι : Type) (b : HilbertBasis ι ℂ Ambient),
    Budget M (fun i => ‖⟪b i,A (b i)⟫_ℂ‖) ∧
    ∀ (κ : Type) (c : HilbertBasis κ ℂ Ambient), spatialTrace b A = spatialTrace c A

lemma TraceBound.norm_le (H : TraceBound A M) (b : HilbertBasis ι ℂ Ambient) :
    ‖spatialTrace b A‖ ≤ M :=
  (norm_tsum_le_tsum_norm (H ι b).1.1).trans (H ι b).1.2

theorem trace_chain (hM : 0 ≤ M) (hN : 0 ≤ N)
    (ht : ∀ i, ‖T i‖ ≤ N) (hz : ∀ i, ‖Z i‖ ≤ P)
    (hs : ∀ i j, Square (T i * T j) M)
    (n : ℕ) (w : Fin (n+4+1) → α) :
    TraceBound (chain T Z (n+4) w) ((M+(N^n*P)^2*M)/2) := by
  obtain ⟨i,j,k,l,r,hr⟩ := chain_four (T:=T) (Z:=Z) n w
  rw [hr]
  intro ι b
  have h₁ := hs i j
  have h₂ := (hs k l).right (chain T Z n r)
  refine ⟨⟨(h₁.product h₂ b).1,(h₁.product h₂ b).2.trans ?_⟩,fun κ c => ?_⟩
  · have hu := pow_le_pow_left₀ (norm_nonneg (chain T Z n r)) (chain_bound hN ht hz n r) 2
    exact div_le_div_of_nonneg_right (add_le_add le_rfl (mul_le_mul_of_nonneg_right hu hM))
      (by norm_num)
  · exact (h₁.exchange h₂ b b).trans (h₂.exchange h₁ b c)

theorem trace_sum [Fintype α] (b : HilbertBasis ι ℂ Ambient)
    (n : ℕ) (hs : ∀ w, TraceBound (chain T Z n w) M) :
    spatialTrace b ((∑ i, T i)^n * (∑ i, Z i)) = ∑ w, spatialTrace b (chain T Z n w) := by
  rw [← chain_sum]
  unfold spatialTrace
  simp_rw [_root_.sum_apply,inner_sum]
  rw [Summable.tsum_finsetSum]
  exact fun w _ => ((hs w ι b).1.1).of_norm

end Polygon.Hexagon.Packet.Spectral.Window

