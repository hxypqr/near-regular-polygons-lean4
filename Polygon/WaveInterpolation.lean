import Mathlib

/-! Recovering Taylor coefficients from normalized remainders on shrinking grids. -/
noncomputable section
namespace Polygon.Wave
open Matrix Filter Finset
open scoped Topology

variable {m d : ℕ} {δ : ℝ → ℝ}

def expansion (a : ℕ → ℝ) (m : ℕ) (s : ℝ) :=
  ∑ j ∈ range (m+1), a j * s^j

private lemma invert_grid (c : ℝ → Fin (m+1) → ℝ)
    (h : ∀ i : Fin (m+1), Tendsto (fun x => ∑ j : Fin (m+1), (i.val:ℝ)^j.val * c x j)
      (𝓝[>] 0) (𝓝 0)) :
    ∀ j, Tendsto (fun x => c x j) (𝓝[>] 0) (𝓝 0) := by
  let v (i : Fin (m+1)) := (i.val:ℝ)
  let T := (vandermonde v).mulVecLin
  have hi : Function.Injective v := fun _ _ e => Fin.ext (Nat.cast_injective e)
  have hk : T.ker = ⊥ := by
    apply LinearMap.ker_eq_bot.mpr
    change Function.Injective (vandermonde v).mulVec
    rw [mulVec_injective_iff_isUnit, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
      det_vandermonde_ne_zero_iff]
    exact hi
  obtain ⟨S,hS⟩ := T.exists_leftInverse_of_injective hk
  have hT : Tendsto (fun x => T (c x)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [T, mulVecLin_apply, mulVec, dotProduct, vandermonde_apply, v, Pi.zero_apply]
      using h i
  have hs : Tendsto c (𝓝[>] 0) (𝓝 0) := by
    have he := (S.continuous_of_finiteDimensional.tendsto 0).comp hT
    rw [map_zero] at he
    have hf (x : ℝ) : S (T (c x)) = c x := DFunLike.congr_fun hS (c x)
    simpa only [Function.comp_def, hf] using he
  exact tendsto_pi_nhds.mp hs

/-- After division by the mesh size to degree `d`, all coefficients through
degree `d` are recovered, even if the higher coefficients diverge. -/
theorem recover {a : ℝ → ℕ → ℝ} (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0))
    (hp : ∀ᶠ h in 𝓝[>] (0:ℝ), δ h ≠ 0) (hd : d ≤ m)
    (h : ∀ i : Fin (m+1), Tendsto
      (fun x => expansion (a x) m (δ x*i.val) / (δ x)^d) (𝓝[>] 0) (𝓝 0))
    (j : ℕ) (hj : j ≤ d) : Tendsto (fun x => a x j) (𝓝[>] 0) (𝓝 0) := by
  let c (x : ℝ) (k : Fin (m+1)) := a x k.val * (δ x)^k.val / (δ x)^d
  have ht := invert_grid c (by
    intro i
    apply (h i).congr'
    filter_upwards with x
    rw [expansion, ← Fin.sum_univ_eq_sum_range, Finset.sum_div]
    apply sum_congr rfl
    intro k _
    rw [mul_pow]
    unfold c
    ring)
  let k : Fin (m+1) := ⟨j,by omega⟩
  have hr := (ht k).mul (hδ.pow (d-j))
  rw [zero_mul] at hr
  apply hr.congr'
  filter_upwards [hp] with x hx
  change (a x j * (δ x)^j / (δ x)^d) * (δ x)^(d-j) = a x j
  rw [div_mul_eq_mul_div, mul_assoc, ← pow_add, Nat.add_sub_of_le hj, mul_div_cancel_right₀ _
    (pow_ne_zero _ hx)]

/-- The three estimates correspond to the wave approximation, the Taylor
remainder of the rescaled trace, and the Taylor remainder of its model. -/
theorem coefficient_limit {B : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {a : ℝ → ℕ → ℝ} {b : ℕ → ℝ}
    (hδ : Tendsto δ (𝓝[>] 0) (𝓝 0)) (hp : ∀ᶠ h in 𝓝[>] (0:ℝ), δ h ≠ 0)
    (hd : d ≤ m)
    (hBF : ∀ i : Fin (m+1), Tendsto
      (fun x => (B x (δ x*i.val) - F (δ x*i.val)) / (δ x)^d) (𝓝[>] 0) (𝓝 0))
    (hB : ∀ i : Fin (m+1), Tendsto
      (fun x => (B x (δ x*i.val) - expansion (a x) m (δ x*i.val)) / (δ x)^d)
      (𝓝[>] 0) (𝓝 0))
    (hF : ∀ i : Fin (m+1), Tendsto
      (fun x => (F (δ x*i.val) - expansion b m (δ x*i.val)) / (δ x)^d)
      (𝓝[>] 0) (𝓝 0))
    (j : ℕ) (hj : j ≤ d) : Tendsto (fun x => a x j) (𝓝[>] 0) (𝓝 (b j)) := by
  have ht : Tendsto (fun x => a x j - b j) (𝓝[>] 0) (𝓝 0) := by
    apply recover (a := fun x l => a x l - b l) hδ hp hd _ j hj
    intro i
    have hv := ((hBF i).sub (hB i)).add (hF i)
    rw [sub_zero, add_zero] at hv
    apply hv.congr'
    filter_upwards with x
    simp only [expansion, sub_mul, sum_sub_distrib]
    ring
  simpa only [sub_add_cancel, zero_add] using ht.add_const (b j)

end Polygon.Wave

