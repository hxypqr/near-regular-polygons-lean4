import Polygon.OrbitHexWaveBandTrace

/-! A quantitative rank bound for the spectral band gives the exact
loss of two powers of h in the passage from operator to trace errors. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Tail Transfer Finset
open scoped InnerProductSpace

variable {K : Body} {C : Cutoff} {h B σ : ℝ}

lemma high_mode (hh : 0 < h) (hσ : 0 < σ) (hs : σ ≤ spectralSlope K)
    (hb : ∀ r, C.band.weight r ≠ 0 → r ≤ B)
    (i : ℕ) (hi : ⌊B^2/(σ*h^2)⌋₊ ≤ i) : band K C h (basis K i) = 0 := by
  have hl : B^2/(σ*h^2) < (i:ℝ)+1 := (Nat.lt_floor_add_one _).trans_le
    (add_le_add_left (Nat.cast_le.mpr hi) _)
  have he : C.band.weight (h*speed K i) = 0 := by
    by_contra hn
    have hq := pow_le_pow_left₀ (show 0 ≤ h * speed K i by unfold speed; positivity)
      (hb _ hn) 2
    rw [mul_pow,speed,sq_sqrt (eigen_nonneg _ _)] at hq
    rw [div_lt_iff₀ (by positivity)] at hl
    have ha := (mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ (i:ℝ)+1)).trans
      (eigen_linear K i)
    linarith only [hl,hq,mul_le_mul_of_nonneg_left ha (sq_nonneg h)]
  rw [band_basis,bandCoeff,Cutoff.chi,he,zero_mul,Complex.ofReal_zero,zero_smul]

theorem bandTrace_bound (hh : 0 < h) (hσ : 0 < σ) (hs : σ ≤ spectralSlope K)
    (hb : ∀ r, C.band.weight r ≠ 0 → r ≤ B)
    (A : Operators (Mass K)) :
    ‖bandTrace K C h A‖ ≤ B^2/(σ*h^2) * (‖A‖ * (chiBound C).choose) := by
  let N := ⌊B^2/(σ*h^2)⌋₊
  have hf (i : ℕ) :
      ‖⟪basis K i,A (band K C h (basis K i))⟫_ℂ‖ ≤ ‖A‖ * (chiBound C).choose := by
    refine (norm_inner_le_norm (𝕜:=ℂ) (basis K i) (A (band K C h (basis K i)))).trans ?_
    rw [(basis K).orthonormal.norm_eq_one,one_mul]
    refine (A.le_opNorm (band K C h (basis K i))).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg A))
    refine ((band K C h).le_opNorm (basis K i)).trans ?_
    rw [(basis K).orthonormal.norm_eq_one,mul_one]
    exact band_norm _ _ _
  rw [bandTrace_fin _ _ N (high_mode hh hσ hs hb)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
    (mul_nonneg (norm_nonneg A) (chiBound C).choose_spec.1)

end Polygon.Hexagon.Packet.Spectral
