import Polygon.CapacityBesselPair
import Polygon.CapacityCornerFits

/-! # Positivity of the leading coefficient from the interior arc -/

noncomputable section
namespace Polygon
namespace Capacity.Bessel.Chart
open Set Real Dirichlet

variable {S : Chart} {f : Plane → ℝ} {Λ : ℝ}

theorem Classical.amplitude_pos (h : S.Classical f Λ) (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1)
    (hp : ∀ t ∈ Ioo 0 π, 0 < f (S.point 1 t)) : 0 < S.amplitude f Λ := by
  let T := h.sector h₀ h₁
  have hc : ∀ t ∈ Ioo 0 π, 0 < T.trace t := by
    intro t ht
    unfold T
    rw [h.trace h₀ h₁ t (Ioo_subset_Icc_self ht)]
    exact div_pos (hp _ ht) (Real.rpow_pos_of_pos S.radius_pos _)
  have hm : 0 < Arc.moment T.trace 0 := by
    simp only [Arc.moment,Arc.basis,zero_add,Nat.cast_one,one_mul]
    refine intervalIntegral.integral_pos pi_pos (T.continuous.mul continuous_sin).continuousOn ?_ ?_
    · intro t ht
      rcases ht.2.eq_or_lt with rfl|hlt
      · simp
      exact (mul_pos (hc t ⟨ht.1,hlt⟩) (sin_pos_of_pos_of_lt_pi ht.1 hlt)).le
    let hz : π/2 ∈ Ioo 0 π := ⟨half_pos pi_pos,half_lt_self pi_pos⟩
    exact ⟨π/2,Ioo_subset_Icc_self hz,mul_pos (hc _ hz) (sin_pos_of_pos_of_lt_pi hz.1 hz.2)⟩
  rw [← h.leading_eq h₀ h₁,leading,Arc.coeff]
  refine div_pos (div_pos hm (half_pos pi_pos)) ?_
  have hb := (T.expansion.arc_factor 0).1
  simp only [Nat.cast_zero,zero_add,one_mul] at hb
  exact lt_of_lt_of_le (by norm_num : (0:ℝ) < 2/3) hb

theorem Classical.amplitude_pos_of_fits {K : Body} (h : S.Classical f Λ)
    (h₀ : 0 ≤ Λ) (h₁ : Λ*S.ρ^2 ≤ 1) (hs : Corner.Fits K S)
    (hp : ∀ p ∈ interior K.pts, 0 < f p) : 0 < S.amplitude f Λ :=
  h.amplitude_pos h₀ h₁ fun _ ht => hp _ (hs.arc _ ht)

end Capacity.Bessel.Chart
end Polygon
