import Polygon.OrbitWordParamConeJetPacketMoving
import Polygon.OrbitHexWaveSommerfeldMovingWave

/-! # Uniform preservation of bounded sets of Schwartz profiles

Both the propagation symbol and the physical masks act on a bounded
family, not just on an individual incident packet. This allows iteration
through any fixed finite number of propagators. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent.Moving
open Real Filter Topology Set Metric MeasureTheory FourierTransform
open Transfer.Ray Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff InnerProductSpace ComplexConjugate SchwartzMap
variable {r R : ℝ} {S : Set 𝓢(Plane,ℂ)}

theorem bounded_derivatives (hS : Bornology.IsVonNBounded ℂ S) (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ η : Plane,
      ‖η‖^l * ‖iteratedFDeriv ℝ k g η‖ ≤ M := by
  obtain ⟨M,hM,h⟩ := (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mp
    hS (l,k)
  exact ⟨M,hM.le,fun g hg η => (SchwartzMap.le_seminorm ℂ l k g η).trans (h g hg).le⟩

theorem bounded_jets (hS : Bornology.IsVonNBounded ℂ S) (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ η : Plane,
      (1+‖η‖)^l * ‖iteratedFDeriv ℝ k g η‖ ≤ M := by
  obtain ⟨A,hA,ha⟩ := bounded_derivatives hS 0 k
  obtain ⟨B,hB,hb⟩ := bounded_derivatives hS l k
  refine ⟨2^l * (A+B),by positivity,fun g hg η => ?_⟩
  rcases le_total ‖η‖ 1 with h|h
  · have he := ha g hg η
    rw [pow_zero,one_mul] at he
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
      (he.trans (le_add_of_nonneg_right hB)) (norm_nonneg _) (by positivity)
  calc
    _ ≤ (2*‖η‖)^l * ‖iteratedFDeriv ℝ k g η‖ := by gcongr;linarith
    _ = 2^l * (‖η‖^l * ‖iteratedFDeriv ℝ k g η‖) := by rw [mul_pow,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left ((hb g hg η).trans (le_add_of_nonneg_left hA))
      (by positivity)

theorem bounded_product (hS : Bornology.IsVonNBounded ℂ S)
    {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) (l k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ g ∈ S, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
      (∀ j x, ‖iteratedFDeriv ℝ j f x‖ ≤ A j * (1+‖x‖)^j) → ∀ x,
        ‖x‖^l * ‖iteratedFDeriv ℝ k (fun y => f y * g y) x‖ ≤ M := by
  choose B hB hb using bounded_jets hS
  let M := ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * A j * B (l+j) (k-j)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (by positivity) (hA _)) (hB _ _)
  refine ⟨M,hM,fun g hg f hf ha η => ?_⟩
  have he := norm_iteratedFDeriv_mul_le hf (g.smooth ⊤) η (n:=k) (WithTop.coe_le_coe.mpr le_top)
  refine (mul_le_mul_of_nonneg_left he (pow_nonneg (norm_nonneg η) l)).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg η)
    (le_add_of_nonneg_left zero_le_one) l)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (ha j η) (by positivity)) (norm_nonneg _))
    (by positivity) (by positivity)).trans ?_
  have hx := hb (l+j) (k-j) g hg η
  rw [pow_add] at hx
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hx
    (mul_nonneg (Nat.cast_nonneg (k.choose j)) (hA j)))

theorem bounded_of_product (hS : Bornology.IsVonNBounded ℂ S)
    {A : ℕ → ℝ} (hA : ∀ j, 0 ≤ A j) {T : Set 𝓢(Plane,ℂ)}
    (ht : ∀ u ∈ T, ∃ g ∈ S, ∃ f : Plane → ℂ, ContDiff ℝ ∞ f ∧
      (∀ j x, ‖iteratedFDeriv ℝ j f x‖ ≤ A j * (1+‖x‖)^j) ∧
      ⇑u = fun x => f x * g x) : Bornology.IsVonNBounded ℂ T := by
  apply (schwartz_withSeminorms ℂ Plane ℂ).isVonNBounded_iff_seminorm_bounded.mpr
  rintro ⟨l,k⟩
  obtain ⟨M,hM,h⟩ := bounded_product hS hA l k
  refine ⟨M+1,by positivity,fun u hu => lt_of_le_of_lt
    (SchwartzMap.seminorm_le_bound ℂ l k u hM ?_) (lt_add_one _)⟩
  obtain ⟨g,hg,f,hf,hb,he⟩ := ht u hu
  rw [he]
  exact h g hg f hf hb

theorem cut_family (hr : 0 < r) (R : ℝ) (hS : Bornology.IsVonNBounded ℂ S) :
    Bornology.IsVonNBounded ℂ (⋃ a : Frame r R, a.cut hr '' S) := by
  choose A hA ha using symbol_bound hr R
  apply bounded_of_product hS hA
  intro u hu
  obtain ⟨a,g,hg,rfl⟩ := mem_iUnion.mp hu
  exact ⟨g,hg,symbol hr a.ξ a.s a.t,symbol_smooth hr a.small.1 a.band.1 a.t,
    fun j => ha j _ a.band _ a.time _ a.small,rfl⟩

theorem envelope_family (hr : 0 < r) (R : ℝ) (hS : Bornology.IsVonNBounded ℂ S) :
    Bornology.IsVonNBounded ℂ (⋃ a : Frame r R, a.envelope hr '' S) := by
  have hb := (cut_family hr R (hS.image (fourierCLM ℂ 𝓢(Plane,ℂ)))).image
    (fourierInvCLM ℂ 𝓢(Plane,ℂ))
  apply hb.subset
  intro u hu
  obtain ⟨a,g,hg,rfl⟩ := mem_iUnion.mp hu
  exact ⟨a.cut hr (𝓕 g),mem_iUnion.mpr ⟨a,_,⟨g,hg,rfl⟩,rfl⟩,rfl⟩

end Polygon.Transfer.NormalForm.Sectors.Coherent.Moving

