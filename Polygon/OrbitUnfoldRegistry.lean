import Polygon.OrbitSeamClock

/-! # Comparing an axis with a time origin, including wrap at the endpoints -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Set MeasureTheory Filter

namespace Registry
def Reads (L : ℝ) (g f : ℝ → ℝ) :=
  ∃ τ ∈ Icc 0 L, ∀ᵐ t ∂volume.restrict (Icc 0 L),
    f t = g (t-τ-L) + g (t-τ) + g (t-τ+L)

lemma integral {L : ℝ} {g f : ℝ → ℝ} (h : Reads L g f)
    (hi : Integrable g) (hs : ∀ t, g t ≠ 0 → |t| < L) :
    (∫ t in Icc 0 L, f t) = ∫ t, g t := by
  obtain ⟨τ,hτ,he⟩ := h
  have h₁ := hτ.1
  have h₂ := hτ.2
  have hu : ∀ t ∉ Ioc (-τ-L) (L-τ+L), g t = 0 := by
    intro t ht
    exact by_contra fun hn => ht (by
      obtain ⟨ha,hb⟩ := abs_lt.mp (hs t hn)
      exact ⟨by linarith,by linarith⟩)
  have hp : 0 ≤ L := h₁.trans h₂
  have hi' (c : ℝ) : IntervalIntegrable (fun t => g (t+c)) volume 0 L :=
    (hi.comp_add_right c).intervalIntegrable
  rw [integral_congr_ae he,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hp,← setIntegral_eq_integral_of_forall_compl_eq_zero hu,
    ← intervalIntegral.integral_of_le (by linarith : -τ-L ≤ L-τ+L)]
  simp_rw [show ∀ t : ℝ, t-τ-L = t+(-τ-L) by intro t; ring,
    show ∀ t : ℝ, t-τ+L = t+(-τ+L) by intro t; ring,sub_eq_add_neg]
  rw [intervalIntegral.integral_add ((hi' _).add (hi' _)) (hi' _),
    intervalIntegral.integral_add (hi' _) (hi' _),
    intervalIntegral.integral_comp_add_right,intervalIntegral.integral_comp_add_right,
    intervalIntegral.integral_comp_add_right]
  simp only [zero_add,← add_assoc]
  rw [show L + -τ + -L = -τ by ring,show -τ + L = L + -τ by ring]
  rw [intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable,
    intervalIntegral.integral_add_adjacent_intervals hi.intervalIntegrable hi.intervalIntegrable]

end Registry

end Polygon.Transfer.NormalForm.Sectors.Unfold
