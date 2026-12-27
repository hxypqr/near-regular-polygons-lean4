import Polygon.Basic
import Polygon.Clusters
import Polygon.ClusterLinear

/-! # Cluster estimates for the normalized traces of planar bodies -/

noncomputable section
namespace Polygon.Clusters
open Real Filter Finset
open scoped Topology

lemma total_body (P K : Body) (B t : ℝ) :
    total (eigen P) (eigen K) B t = (U P t - U K t)/B := by
  rw [U,U,← mul_sub]
  rfl

lemma cut_body (P K : Body) (B t : ℝ) (m : ℕ) :
    cut (eigen P) (eigen K) B t m = (firstHeat P t m - firstHeat K t m)/B := by
  rw [cut,firstHeat,firstHeat,← mul_sub,sum_sub_distrib]

/-- Finite eigenvalue errors of smaller order than B give the same
smallness for any fixed normalized heat prefix. -/
theorem prefix_small {P K : ℕ → Body} {B : ℕ → ℝ}
    (hB : ∀ i, 0 < B i) (hp : ∀ i j, 0 ≤ eigen (P i) j) (hk : ∀ i j, 0 ≤ eigen (K i) j)
    (hsmall : ∀ j, Tendsto (fun i => (eigen (P i) j - eigen (K i) j) / B i) atTop (𝓝 0))
    (m : ℕ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun i => (firstHeat (P i) t m - firstHeat (K i) t m) / B i) atTop (𝓝 0) := by
  have he := tendsto_finsetSum (range m) (fun j _ => exp_diff_small
    (u := fun i => eigen (P i) j) (v := fun i => eigen (K i) j)
    hB (fun i => hp i j) (fun i => hk i j) (hsmall j) ht)
  simpa only [firstHeat,← mul_sub,← sum_sub_distrib,← sum_div, mul_div_assoc, sum_const_zero,
    mul_zero] using he.const_mul (4*π*t)

variable {Q K : ℕ → Body} {B c : ℕ → ℝ} {m : ℕ → ℕ} {a a₀ b t₀ t : ℝ}

theorem earliest_body (hxy : ∀ i j, eigen (Q i) j ≤ eigen (K i) j) (ht : 0 < t)
    (hs : ∀ i, Summable (fun j => exp (-t*eigen (Q i) j))) (hB : ∀ i, 0 < B i)
    (hL : Tendsto (fun i => (U (Q i) t - U (K i) t)/B i) atTop (𝓝 a))
    (hS : ∀ H, Tendsto (fun i =>
      (firstHeat (Q i) t (m H) - firstHeat (K i) t (m H))/B i) atTop (𝓝 (c H)))
    (hc : Tendsto c atTop (𝓝 b)) :
    b ≤ a := by
  refine earliest (x := fun i => eigen (Q i)) (y := fun i => eigen (K i)) (m := m)
    hxy ht hs hB ?_ ?_ hc
  · simpa only [total_body] using hL
  · intro H; simpa only [cut_body] using hS H

theorem later_body (hx : ∀ i, Monotone (eigen (Q i)))
    (hxy : ∀ i j, eigen (Q i) j ≤ eigen (K i) j) (ht₀ : 0 < t₀) (ht : t₀ < t)
    (hs : ∀ i, Summable (fun j => exp (-t₀*eigen (Q i) j))) (hB : ∀ i, 0 < B i)
    (hgap : ∀ H : ℕ, ∀ᶠ i in atTop, (H:ℝ) ≤ eigen (Q i) (m H))
    (hL : Tendsto (fun i => (U (Q i) t - U (K i) t)/B i) atTop (𝓝 a))
    (hS : ∀ H, Tendsto (fun i =>
      (firstHeat (Q i) t (m H) - firstHeat (K i) t (m H))/B i) atTop (𝓝 (c H)))
    (hc : Tendsto c atTop (𝓝 b))
    (hL₀ : Tendsto (fun i => (U (Q i) t₀ - U (K i) t₀)/B i) atTop (𝓝 a₀)) :
    a = b := by
  refine later (x := fun i => eigen (Q i)) (y := fun i => eigen (K i)) (m := m) (a₀ := a₀)
    hx hxy ht₀ ht hs hB hgap ?_ ?_ hc ?_
  · simpa only [total_body] using hL
  · intro H; simpa only [cut_body] using hS H
  · simpa only [total_body] using hL₀

end Polygon.Clusters
