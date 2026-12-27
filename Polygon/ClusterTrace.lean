import Polygon.ClusterExponential

/-! # Positive normalized heat differences and quantitative tail control

The sequences start at index zero. A cutoff m retains the first m terms,
so x m is the first omitted eigenvalue. The prefactor 4πt accounts for
one of the two time ratios in the final estimate.
-/

noncomputable section
namespace Polygon.Clusters
open Real Finset

def heat (x : ℕ → ℝ) (t : ℝ) : ℝ := ∑' j, exp (-t*x j)

def total (x y : ℕ → ℝ) (B t : ℝ) : ℝ :=
  4*π*t*(heat x t - heat y t)/B

def cut (x y : ℕ → ℝ) (B t : ℝ) (m : ℕ) : ℝ :=
  4*π*t*(∑ j ∈ range m, (exp (-t*x j) - exp (-t*y j)))/B

variable {x y : ℕ → ℝ} {B t₀ t H : ℝ} {m : ℕ}

/-- A sorted lower spectrum and summability at the earlier time suffice. -/
lemma summable_later (hx : Monotone x) (ht : t₀ ≤ t)
    (hs : Summable (fun j => exp (-t₀*x j))) :
    Summable (fun j => exp (-t*x j)) :=
  Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
    (fun j => exp_compare ht (hx (Nat.zero_le j))) (hs.mul_left _)

lemma summable_above (hxy : ∀ j, x j ≤ y j) (ht : 0 ≤ t)
    (hs : Summable (fun j => exp (-t*x j))) :
    Summable (fun j => exp (-t*y j)) :=
  Summable.of_nonneg_of_le (fun _ => (exp_pos _).le)
    (fun j => sub_nonneg.mp (exp_diff_nonneg ht (hxy j))) hs

lemma heat_sub (hxy : ∀ j, x j ≤ y j) (ht : 0 ≤ t)
    (hs : Summable (fun j => exp (-t*x j))) :
    heat x t - heat y t = ∑' j, (exp (-t*x j) - exp (-t*y j)) :=
  (hs.tsum_sub (summable_above hxy ht hs)).symm

theorem total_sub_cut (hxy : ∀ j, x j ≤ y j) (ht : 0 ≤ t)
    (hs : Summable (fun j => exp (-t*x j))) (B : ℝ) (m : ℕ) :
    total x y B t - cut x y B t m =
      4*π*t/B * ∑' j, (exp (-t*x (j+m)) - exp (-t*y (j+m))) := by
  have hd := hs.sub (summable_above hxy ht hs)
  rw [total, cut, heat_sub hxy ht hs, ← hd.sum_add_tsum_nat_add m]
  ring

theorem cut_nonneg (hxy : ∀ j, x j ≤ y j) (ht : 0 ≤ t) (hB : 0 < B) (m : ℕ) :
    0 ≤ cut x y B t m :=
  div_nonneg (mul_nonneg (by positivity)
    (sum_nonneg fun j _ => exp_diff_nonneg ht (hxy j))) hB.le

theorem tail_nonneg (hxy : ∀ j, x j ≤ y j) (ht : 0 ≤ t)
    (hs : Summable (fun j => exp (-t*x j))) (hB : 0 < B) (m : ℕ) :
    0 ≤ total x y B t - cut x y B t m := by
  rw [total_sub_cut hxy ht hs]
  exact mul_nonneg (by positivity) (tsum_nonneg fun j => exp_diff_nonneg ht (hxy _))

theorem total_nonneg (hxy : ∀ j, x j ≤ y j) (ht : 0 ≤ t)
    (hs : Summable (fun j => exp (-t*x j))) (hB : 0 < B) :
    0 ≤ total x y B t :=
  (cut_nonneg hxy ht hB 0).trans (sub_nonneg.mp (tail_nonneg hxy ht hs hB 0))

/-- Compare a later tail to the same tail at the earlier time. -/
theorem tail_le_tail (hx : Monotone x) (hxy : ∀ j, x j ≤ y j)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hs : Summable (fun j => exp (-t₀*x j))) (hB : 0 < B) (hh : H ≤ x m) :
    total x y B t - cut x y B t m ≤
      (t/t₀)^2 * exp (-(t-t₀)*H) * (total x y B t₀ - cut x y B t₀ m) := by
  have ht' := ht₀.trans_le ht
  have hs' := summable_later hx ht hs
  have h₀ := (summable_nat_add_iff m).mpr (hs.sub (summable_above hxy ht₀.le hs))
  have h₁ := (summable_nat_add_iff m).mpr (hs'.sub (summable_above hxy ht'.le hs'))
  have he := h₁.tsum_le_tsum
    (fun j => exp_diff_le ht₀ ht (hh.trans (hx (Nat.le_add_left m j))) (hxy (j+m)))
    (h₀.mul_left (t/t₀ * exp (-(t-t₀)*H)))
  rw [tsum_mul_left] at he
  rw [total_sub_cut hxy ht'.le hs',total_sub_cut hxy ht₀.le hs]
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 4*π*t/B)).trans_eq ?_
  field_simp

/-- Normalized spectral tail control. Only the full earlier heat
difference is needed on the right. -/
theorem tail_bound (hx : Monotone x) (hxy : ∀ j, x j ≤ y j)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t)
    (hs : Summable (fun j => exp (-t₀*x j))) (hB : 0 < B) (hh : H ≤ x m) :
    0 ≤ total x y B t - cut x y B t m ∧
    total x y B t - cut x y B t m ≤
      (t/t₀)^2 * exp (-(t-t₀)*H) * total x y B t₀ := by
  refine ⟨tail_nonneg hxy (ht₀.le.trans ht) (summable_later hx ht hs) hB m, ?_⟩
  exact (tail_le_tail hx hxy ht₀ ht hs hB hh).trans (mul_le_mul_of_nonneg_left
    (sub_le_self _ (cut_nonneg hxy ht₀.le hB m)) (by positivity))

end Polygon.Clusters
