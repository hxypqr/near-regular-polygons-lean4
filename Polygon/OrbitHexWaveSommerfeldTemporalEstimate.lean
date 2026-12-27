import Polygon.OrbitHexWaveSommerfeldTemporalMoment

/-! A normalized moment envelope that can be multiplied along a path
without deciding which time coordinate caused the mismatch. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Temporal
open Real Filter Topology Set MeasureTheory Tail Transfer NormalForm.Cone CornerRate

variable (W : Slab) {C : Cutoff} (hc : Away C) {a : ℝ}

def weight (j : ℕ) (h t u : ℝ) := 1 + (|u-t|^(2*j))/h^(2*j)

lemma weight_one (j : ℕ) {h : ℝ} (hh : 0 < h) (t u : ℝ) : 1 ≤ weight j h t u :=
  le_add_of_nonneg_right (by positivity)

lemma weight_large (j : ℕ) {h t u : ℝ} (hh : 0 < h) (hg : √h < |u-t|) :
    1 ≤ h^j * weight j h t u := by
  have he : h^j ≤ |u-t|^(2*j) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ hh.le ((sq_sqrt hh.le).symm.le.trans
      (pow_le_pow_left₀ (sqrt_nonneg _) hg.le 2)) j
  unfold weight
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (le_add_of_nonneg_left (by norm_num : 0 ≤ (1:ℝ))) (by positivity : 0 ≤ h^j))
  rw [← mul_div_assoc,le_div_iff₀ (by positivity),one_mul,
    two_mul,pow_add]
  rw [two_mul] at he
  exact mul_le_mul_of_nonneg_left he (by positivity)

lemma envelope_bound (ha : 0 < a) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ δ ∈ Ioo (0:ℝ) π, a ≤ π-δ → ∀ (x y : Plane) (h t : ℝ),
    0 < h → h ≤ 1 →
    let f := fun u => weight j h t u * ‖response W hc δ x y h t u‖
    Integrable f ∧ (∫ u, f u) ≤ M / h^2 := by
  obtain ⟨A,hA,ha'⟩ := moment_integral W hc ha 0
  obtain ⟨B,hB,hb⟩ := moment_integral W hc ha (2*j)
  refine ⟨A+B,by positivity,fun δ hd hδ x y h t hh hu => ?_⟩
  have h₀ := ha' δ hd hδ x y h t hh hu
  have h₁ := hb δ hd hδ x y h t hh hu
  simp only [pow_zero,one_mul,mul_one] at h₀
  dsimp only at h₁ ⊢
  simp only [weight,add_mul,one_mul,div_mul_eq_mul_div]
  have hi := h₁.1.div_const (h^(2*j))
  refine ⟨h₀.1.add hi,?_⟩
  rw [integral_add h₀.1 hi,integral_div,add_div]
  refine add_le_add h₀.2 ((div_le_div_of_nonneg_right h₁.2 (by positivity)).trans_eq ?_)
  field_simp

end Polygon.Hexagon.Packet.Spectral.Temporal
