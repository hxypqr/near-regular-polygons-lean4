import Polygon.OrbitHexWaveSommerfeldPair
import Polygon.OrbitHexWavePatchHalf

/-! Transport the square-sum estimate to the common ambient plane. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail ContinuousLinearMap Charts
open scoped InnerProductSpace

variable {K : Body} {M : ℝ}

theorem lift_square {A : Operators (Mass K)}
    (ha : Budget M (fun i => ‖A (basis K i)‖^2)) :
    Square (padded K A) M := by
  let b := basis K
  have hs : Budget M (fun i => ‖adjoint A (b i)‖^2) := by
    let u (i j : ℕ) := ‖⟪b j,A (b i)⟫_ℂ‖^2
    have he : Budget M (fun i => ∑' j, u i j) := by
      simp_rw [u,parseval]
      exact ha
    have hg := Budget.exchange (t:=u) (fun i j => sq_nonneg _)
      (fun i => b.orthonormal.inner_products_summable (A (b i))) he
    have ht (i j : ℕ) : u i j = ‖⟪b i,adjoint A (b j)⟫_ℂ‖^2 := by
      unfold u
      rw [← adjoint_inner_left,norm_inner_symm]
    simp_rw [ht,parseval] at hg
    exact hg
  intro ι e
  let t (i : ℕ) (j : ι) := ‖⟪e j,(adjoint A (b i)).val⟫_ℂ‖^2
  have he : Budget M (fun i => ∑' j, t i j) := by
    simp_rw [t,parseval]
    exact hs
  have hg := Budget.exchange (t:=t) (fun i j => sq_nonneg _)
    (fun i => e.orthonormal.inner_products_summable (adjoint A (b i)).val) he
  have ht (i : ℕ) (j : ι) :
      t i j = ‖⟪b i,A ((closed K).orthogonalProjectionOnto (e j))⟫_ℂ‖^2 := by
    unfold t
    rw [← Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
      adjoint_inner_right,norm_inner_symm]
  simp_rw [ht,parseval] at hg
  exact hg

theorem double_square {T : Operators (Mass K)} {d : ℕ → ℂ}
    (ht : ∀ i, T (basis K i) = d i • basis K i)
    (hd : Budget M (fun i => ‖d i‖^4))
    (B : Operators Ambient) :
    Square (padded K T * B * padded K T) (‖B‖^2*M) := by
  have e : padded K T * B * padded K T = padded K (T * restrictTo K B * T) := by
    ext1 v
    rfl
  rw [e]
  apply lift_square
  have hr := pair_sum (basis K) ht (restrictTo K B) hd
  have hm := (tsum_nonneg (fun i => by positivity : ∀ i, 0 ≤ ‖d i‖^4)).trans hd.2
  exact ⟨hr.1,hr.2.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg (restrictTo K B)) (restrictTo_bound K B) 2) hm)⟩

end Polygon.Hexagon.Packet.Spectral.Window

