import Polygon.BridgeCorner

/-! Recover the density comparison from the leading coefficient
of the normal derivative of the first eigenfunction. -/
noncomputable section
namespace Polygon.SideKernel
open Real Set Filter Topology

theorem density_of_trace {q σ : ℝ → ℝ} {ν d : ℝ} (hd : d ≠ 0)
    (he : ∀ᶠ x in 𝓝[>] (0:ℝ), q x = (σ x)^2)
    (h : Tendsto (fun x => σ x / x^(ν-1)) (𝓝[>] (0:ℝ)) (𝓝 d)) :
    ∃ A B η : ℝ, 0 < A ∧ 0 < B ∧ 0 < η ∧ η ≤ 1/2 ∧ Density q A B ν η := by
  have hp := sq_pos_of_ne_zero hd
  have hsmall := (h.pow 2).eventually (Ioo_mem_nhds
    (by linarith : d^2/2 < d^2) (by linarith : d^2 < 2*d^2))
  obtain ⟨r,hr,hr'⟩ := (nhdsGT_basis 0).mem_iff.mp (he.and hsmall)
  refine ⟨d^2/2,2*d^2,min (r/2) (1/2),by positivity,by positivity,by positivity,
    min_le_right ..,?_⟩
  intro x hx hx'
  obtain ⟨h₁,h₂⟩ := hr' (show x ∈ Ioo (0:ℝ) r from
    ⟨hx,lt_of_le_of_lt (hx'.trans (min_le_left ..)) (half_lt_self hr)⟩)
  change (σ x / x^(ν-1))^2 ∈ Ioo (d^2/2) (2*d^2) at h₂
  rw [div_pow,← rpow_mul_natCast hx.le,Nat.cast_ofNat,mul_comm (ν-1)] at h₂
  rw [h₁]
  exact ⟨(le_div_iff₀ (by positivity)).mp h₂.1.le,(div_le_iff₀ (by positivity)).mp h₂.2.le⟩

theorem corner_order {n : ℕ} (hn : 3 ≤ n) : 1 < (n:ℝ)/(n-2:ℝ) := by
  have hn' : (3:ℝ) ≤ n := by exact_mod_cast hn
  rw [one_lt_div (by linarith : 0 < (n:ℝ)-2)]
  linarith

end Polygon.SideKernel
