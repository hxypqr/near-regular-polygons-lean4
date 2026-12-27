import Polygon.ClusterLimits
import Polygon.ClusterTrace

/-! # Identifying limits at the first and subsequent observation times -/

noncomputable section
namespace Polygon.Clusters
open Real Filter
open scoped Topology

variable {x y : ℕ → ℕ → ℝ} {B c : ℕ → ℝ} {m : ℕ → ℕ} {a a₀ b t₀ t : ℝ}

theorem earliest (hxy : ∀ i j, x i j ≤ y i j) (ht : 0 < t)
    (hs : ∀ i, Summable (fun j => exp (-t*x i j))) (hB : ∀ i, 0 < B i)
    (hL : Tendsto (fun i => total (x i) (y i) (B i) t) atTop (𝓝 a))
    (hS : ∀ H, Tendsto (fun i => cut (x i) (y i) (B i) t (m H)) atTop (𝓝 (c H)))
    (hc : Tendsto c atTop (𝓝 b)) :
    b ≤ a := by
  exact limit_le (S := fun i H => cut (x i) (y i) (B i) t (m H)) hL hS hc
    (fun H => Eventually.of_forall fun i => tail_nonneg (hxy i) ht.le (hs i) (hB i) (m H))

theorem later (hx : ∀ i, Monotone (x i)) (hxy : ∀ i j, x i j ≤ y i j)
    (ht₀ : 0 < t₀) (ht : t₀ < t)
    (hs : ∀ i, Summable (fun j => exp (-t₀*x i j))) (hB : ∀ i, 0 < B i)
    (hgap : ∀ H : ℕ, ∀ᶠ i in atTop, (H:ℝ) ≤ x i (m H))
    (hL : Tendsto (fun i => total (x i) (y i) (B i) t) atTop (𝓝 a))
    (hS : ∀ H, Tendsto (fun i => cut (x i) (y i) (B i) t (m H)) atTop (𝓝 (c H)))
    (hc : Tendsto c atTop (𝓝 b))
    (hL₀ : Tendsto (fun i => total (x i) (y i) (B i) t₀) atTop (𝓝 a₀)) :
    a = b := by
  exact limit_eq (C := (t/t₀)^2) (S := fun i H => cut (x i) (y i) (B i) t (m H))
    hL hS hc hL₀ (sub_pos.mpr ht) (fun H => (hgap H).mono fun i hi =>
      tail_bound (hx i) (hxy i) ht₀ ht.le (hs i) (hB i) hi)

end Polygon.Clusters
