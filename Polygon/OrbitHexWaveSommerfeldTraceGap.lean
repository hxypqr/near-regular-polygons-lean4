import Polygon.OrbitHexWaveSommerfeldPower

/-! Trace norm comparison after insertion of the last local window. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Real Transfer Tail
open scoped InnerProductSpace

variable {K : Body} {A B T : Operators (Mass K)} {a b d : ℕ → ℂ}

lemma scalar_bound (ha : ∀ i, A (basis K i) = a i • basis K i) (i : ℕ) :
    ‖a i‖ ≤ ‖A‖ := by
  have hz := A.le_opNorm (basis K i)
  rwa [ha,norm_smul,(basis K).orthonormal.norm_eq_one,mul_one,mul_one] at hz

lemma product_sum (ha : ∀ i, A (basis K i) = a i • basis K i)
    (hd : Summable (fun i => ‖d i‖)) :
    Summable (fun i => a i * d i) := by
  refine Summable.of_norm_bounded (hd.mul_left ‖A‖) (fun i => ?_)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (scalar_bound ha i) (norm_nonneg _)

lemma trace_eq (ha : ∀ i, A (basis K i) = a i • basis K i)
    (ht : ∀ i, T (basis K i) = d i • basis K i) :
    Strict.trace (basis K) (T * A) = ∑' i, a i * d i := by
  apply tsum_congr
  intro i
  change ⟪basis K i,T (A (basis K i))⟫_ℂ = _
  rw [ha,map_smul,ht,smul_smul,inner_smul_right,inner_self_eq_norm_sq_to_K,
    (basis K).orthonormal.norm_eq_one]
  simp

theorem trace_gap (ha : ∀ i, A (basis K i) = a i • basis K i)
    (hb : ∀ i, B (basis K i) = b i • basis K i)
    (ht : ∀ i, T (basis K i) = d i • basis K i)
    (hd : Summable (fun i => ‖d i‖)) :
    ‖Strict.trace (basis K) (T*A) - Strict.trace (basis K) (T*B)‖ ≤
      ‖A-B‖ * (∑' i, ‖d i‖) := by
  have hsub (i : ℕ) : (A-B) (basis K i) = (a i - b i) • basis K i := by
    rw [_root_.sub_apply,ha,hb,sub_smul]
  have h₁ := product_sum ha hd
  have h₂ := product_sum hb hd
  rw [trace_eq ha ht,trace_eq hb ht,← h₁.tsum_sub h₂,← tsum_mul_left]
  refine (norm_tsum_le_tsum_norm (h₁.sub h₂).norm).trans
    (Summable.tsum_le_tsum (fun i => ?_) (h₁.sub h₂).norm (hd.mul_left ‖A-B‖))
  rw [← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (scalar_bound hsub i) (norm_nonneg _)

end Polygon.Hexagon.Packet.Spectral.Window

