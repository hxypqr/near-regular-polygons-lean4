import Polygon.OrbitSpatialChainLocal

/-! # Leading transverse coefficients for a subdivided physical leg -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
open scoped ContDiff
variable {k : ℕ} {g p : Edges k} (hg : ∀ i, 0 < g i)

include hg in
theorem transverse (hp : ∀ i, 0 < p i) :
    ∃ S ∈ 𝓝 (0:Heights k), ∀ a : Heights k → ℂ, ContDiff ℝ ∞ a → HasCompactSupport a →
      tsupport a ⊆ S → ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖(∫ x, phase (travel g p x / h) * a x) -
        phase ((∑ i, p i*g i)/h) * ((↑(√(2*π*h)^k):ℂ) * phase ((k:ℝ)*π/4) *
          ((√((∑ i, g i/p i)/(∏ i, g i/p i)))⁻¹ • a 0))‖ ≤
        √(2*π*h)^k * (h * C) := by
  have he (x) : travel g p x = Positive.Q (morse g p x) + (∑ i, p i*g i) := by
    rw [phase_exact hg hp x,add_comm,Positive.Q,Finset.sum_div]
    simp [Positive.sign]
  obtain ⟨S,hs,H⟩ := Positive.local_stationary (morse_analytic hg hp)
    (morse_zero g p) (det_pos hg hp) (Eventually.of_forall he)
  refine ⟨S,hs,fun a ha hk hS => ?_⟩
  obtain ⟨C,hC,hb⟩ := H a ha hk hS
  refine ⟨C,hC,fun h hh => ?_⟩
  simpa only [Positive.factor_zero hh,morse_det hg hp] using hb h hh

include hg in
theorem common_frequency {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ S ∈ 𝓝 (0:Heights k), ∀ (a : Heights k → ℂ) (A : ℂ),
      ContDiff ℝ ∞ a → HasCompactSupport a → tsupport a ⊆ S →
      a 0 = (∏ i, (√(g i))⁻¹) • A → ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℝ, 0 < h →
      ‖(∫ x, phase (travel g (fun _ => ρ) x / h) * a x) -
        phase (ρ * (∑ i, g i)/h) * ((↑(√(2*π*h)^k):ℂ) * phase ((k:ℝ)*π/4) *
          ((√(ρ^k * ∑ i, g i))⁻¹ • A))‖ ≤ √(2*π*h)^k * (h * C) := by
  obtain ⟨S,hs,H⟩ := transverse hg (fun _ => hρ)
  refine ⟨S,hs,?_⟩
  intro a A ha hk hS hA
  obtain ⟨C,hC,hb⟩ := H a ha hk hS
  refine ⟨C,hC,fun h hh => ?_⟩
  have he := hb h hh
  rw [← Finset.mul_sum,← morse_det hg (fun _ => hρ),hA,smul_smul,mul_comm _ (∏ i, (√(g i))⁻¹),
    ← div_eq_mul_inv,cancel_density hg hρ] at he
  exact he

end Polygon.Transfer.NormalForm.Sectors.Chain

