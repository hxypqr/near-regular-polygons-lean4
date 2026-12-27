import Polygon.ClusterChart

/-! # The one-sided contact at four observation times

The cutoff family need only be cofinal. It need not grow at any prescribed
rate relative to its parameter. At a later time convergence of the full
normalized difference is a consequence of the first observation.
-/

noncomputable section
namespace Polygon.Clusters
open Real Filter
open scoped Topology

variable {m : ℕ → ℕ} {Q K : ℕ → Body} {B z : ℕ → ℝ} {c : ℕ → ℝ → ℝ}
  {g : ℝ → ℝ} {t₀ a₀ : ℝ}

theorem cofinal_gaps (hm : Tendsto m atTop atTop) (hz : Tendsto z atTop atTop)
    (hx : ∀ j, Tendsto (fun i => eigen (Q i) j) atTop (𝓝 (z j))) :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
      ∀ H : ℕ, ∀ᶠ i in atTop, (H:ℝ) ≤ eigen (Q i) (m (k H)) := by
  have he (H : ℕ) : ∃ l, H ≤ l ∧ (H:ℝ) < z (m l) :=
    ((eventually_ge_atTop H).and ((hz.comp hm).eventually_gt_atTop H)).exists
  choose k hk hg using he
  exact ⟨k,tendsto_atTop_mono hk tendsto_id,fun H =>
    ((hx _).eventually (lt_mem_nhds (hg H))).mono fun _ h => h.le⟩

/-- Normalized full trace, with one common scale B for all the times. -/
def Observed (Q K : ℕ → Body) (B : ℕ → ℝ) (t a : ℝ) :=
  Tendsto (fun i => (U (Q i) t - U (K i) t)/B i) atTop (𝓝 a)

/-- The first comparison is an inequality. Every later time gives an
identity for the limiting normalized difference. -/
theorem observed_times (hm : Tendsto m atTop atTop) (hz : Tendsto z atTop atTop)
    (hx : ∀ j, Tendsto (fun i => eigen (Q i) j) atTop (𝓝 (z j)))
    (hmono : ∀ i, Monotone (eigen (Q i)))
    (hxy : ∀ i j, eigen (Q i) j ≤ eigen (K i) j)
    (ht₀ : 0 < t₀) (hs : ∀ i, Summable (fun j => exp (-t₀ * eigen (Q i) j)))
    (hB : ∀ i, 0 < B i)
    (hS : ∀ H t, 0 < t → Tendsto (fun i =>
      (firstHeat (Q i) t (m H) - firstHeat (K i) t (m H))/B i) atTop (𝓝 (c H t)))
    (hg : ∀ t, 0 < t → Tendsto (fun H => c H t) atTop (𝓝 (g t)))
    (hL : Observed Q K B t₀ a₀) :
    g t₀ ≤ a₀ ∧ ∀ t > t₀, Observed Q K B t (g t) := by
  refine ⟨earliest_body (Q := Q) (K := K) (m := m) hxy ht₀ hs hB hL
    (fun H => hS H t₀ ht₀) (hg t₀ ht₀),?_⟩
  obtain ⟨k,hk,hgap⟩ := cofinal_gaps hm hz hx
  intro t ht
  have ht' := ht₀.trans ht
  refine limit_of_tail (C := (t/t₀)^2) (S := fun i H =>
    (firstHeat (Q i) t (m (k H)) - firstHeat (K i) t (m (k H)))/B i)
    (fun H => hS (k H) t ht') ((hg t ht').comp hk) hL (sub_pos.mpr ht) ?_
  intro H
  filter_upwards [hgap H] with i hi
  simpa only [total_body,cut_body] using
    tail_bound (hmono i) (hxy i) ht₀ ht.le (hs i) (hB i) hi

/-- The exact contact predicate used by the four-node contradiction. -/
theorem observed_contact {e T β : ℝ} {v : ℝ → ℝ}
    (he : 0 < e) (he' : e < 1/2) (hT : 0 < T)
    (hm : Tendsto m atTop atTop) (hz : Tendsto z atTop atTop)
    (hx : ∀ j, Tendsto (fun i => eigen (Q i) j) atTop (𝓝 (z j)))
    (hmono : ∀ i, Monotone (eigen (Q i)))
    (hxy : ∀ i j, eigen (Q i) j ≤ eigen (K i) j)
    (hs : ∀ i, Summable (fun j => exp (-(e^2*T)*eigen (Q i) j)))
    (hB : ∀ i, 0 < B i)
    (hS : ∀ H t, 0 < t → Tendsto (fun i =>
      (firstHeat (Q i) t (m H) - firstHeat (K i) t (m H))/B i) atTop (𝓝 (c H t)))
    (hg : ∀ t, 0 < t → Tendsto (fun H => c H t) atTop (𝓝 (β*g t)))
    (hL : Four.AtNodes e (fun x => Observed Q K B (x^2*T) (v x))) :
    Four.Contact e β v (fun x => g (x^2*T)) := by
  obtain ⟨h₁,h₂⟩ := observed_times (g := fun t => β*g t) hm hz hx hmono hxy
    (by positivity : 0 < e^2*T) hs hB hS hg hL.1
  have h (x : ℝ) (hxe : e < x) (hu : Observed Q K B (x^2*T) (v x)) :
      v x = β*g (x^2*T) :=
    tendsto_nhds_unique hu (h₂ (x^2*T)
      (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hxe he.le (by decide : 2 ≠ 0)) hT))
  exact ⟨h₁,h _ he' hL.2.1,h _ (by linarith : e < 3/4) hL.2.2.1,
    h _ (by linarith : e < 1) hL.2.2.2⟩

end Polygon.Clusters
