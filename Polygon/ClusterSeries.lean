import Polygon.Clusters
import Polygon.ClusterFibres
import Polygon.ClusterTight

/-! # Recovering complete heat responses from the cluster shifts

A single convergent heat observation controls the sum of the nonnegative
limiting coefficients there and identifies the limit at every later time.
One only needs the shift of each entire reference eigenspace.
-/

noncomputable section
namespace Polygon.Clusters
open Real Filter Finset
open scoped Topology

variable {z : ℕ → ℝ} {x y : ℕ → ℕ → ℝ} {B : ℕ → ℝ} {w : Set.range z → ℝ}
  {m : ℕ → ℕ} {t₀ t : ℝ}

lemma response_nonneg (hw : ∀ Λ, 0 ≤ w Λ) (t : ℝ) (Λ : Set.range z) :
    0 ≤ response w t Λ :=
  mul_nonneg (by positivity) (hw Λ)

lemma response_summable (hz : Monotone z) (hw : ∀ Λ, 0 ≤ w Λ)
    (ht₀ : 0 < t₀) (ht : t₀ ≤ t) (hs : Summable (response w t₀)) :
    Summable (response w t) := by
  refine Summable.of_nonneg_of_le (response_nonneg hw t) ?_
    (hs.mul_left ((t/t₀)^2 * exp (-(t-t₀)*z 0)))
  intro Λ
  have h : z 0 ≤ Λ.val := by
    obtain ⟨j,hj⟩ := Λ.property
    exact (hz (Nat.zero_le j)).trans_eq hj
  unfold response
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (exp_compare ht h) (by positivity : 0 ≤ 4*π*t^2))
    (hw Λ)) ?_
  apply le_of_eq
  field_simp

lemma response_limit (hm : Tendsto m atTop atTop) (hs : Summable (response w t)) :
    Tendsto (fun H => ∑ Λ ∈ levels z (m H), response w t Λ) atTop
      (𝓝 (∑' Λ, response w t Λ)) :=
  hs.hasSum.comp ((levels_tendsto z).comp hm)

theorem trace_from_clusters {a₀ : ℝ} (ht₀ : 0 < t₀)
    (hz : Monotone z) (hsz : Summable (fun j => exp (-t₀*z j)))
    (hB : ∀ i, 0 < B i) (hmono : ∀ i, Monotone (x i))
    (hxy : ∀ i j, x i j ≤ y i j)
    (hs : ∀ i, Summable (fun j => exp (-t₀*x i j)))
    (hx : ∀ j, Tendsto (fun i => x i j) atTop (𝓝 (z j)))
    (hy : ∀ j, Tendsto (fun i => y i j) atTop (𝓝 (z j)))
    (hw : ShiftLimit x y B z w)
    (hL₀ : Tendsto (fun i => total (x i) (y i) (B i) t₀) atTop (𝓝 a₀)) :
    Summable (response w t₀) ∧ (∑' Λ, response w t₀ Λ) ≤ a₀ ∧
    ∀ t > t₀, Summable (response w t) ∧
      Tendsto (fun i => total (x i) (y i) (B i) t) atTop (𝓝 (∑' Λ, response w t Λ)) := by
  obtain ⟨m,hcut,hgap,hm⟩ := reference_cuts hz ht₀ hsz hx
  have hlevels := (levels_tendsto z).comp hm
  have hpos (Λ : Set.range z) : 0 ≤ w Λ := by
    obtain ⟨H,hH⟩ := (hlevels.eventually_ge_atTop ({Λ} : Finset (Set.range z))).exists
    have he := fibre_exact (hcut H) Λ (singleton_subset_iff.mp hH)
    exact ge_of_tendsto (hw Λ _ he) (Eventually.of_forall fun i =>
      div_nonneg (sum_nonneg fun j _ => sub_nonneg.mpr (hxy i j)) (hB i).le)
  have hparts (t : ℝ) (H : ℕ) := cut_limit hB hxy hx hy hw (hcut H) t
  obtain ⟨hsm,hb⟩ := sum_control (s := fun H => levels z (m H))
    (S := fun i H => cut (x i) (y i) (B i) t₀ (m H))
    (response_nonneg hpos t₀) hlevels hL₀ (hparts t₀)
    (fun H => Eventually.of_forall fun i => tail_nonneg (hxy i) ht₀.le (hs i) (hB i) (m H))
  refine ⟨hsm,hb,fun t ht => ?_⟩
  have hsm' := response_summable hz hpos ht₀ ht.le hsm
  exact ⟨hsm', limit_of_tail (C := (t/t₀)^2)
    (S := fun i H => cut (x i) (y i) (B i) t (m H))
    (hparts t) (response_limit hm hsm') hL₀ (sub_pos.mpr ht)
    (fun H => (hgap H).mono fun i hi =>
      tail_bound (hmono i) (hxy i) ht₀ ht.le (hs i) (hB i) hi)⟩

end Polygon.Clusters
