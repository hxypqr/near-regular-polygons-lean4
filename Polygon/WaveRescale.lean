import Polygon.WaveFinite

/-! Projecting rescaled jets to the highest degree and expanding cycle moments. -/
noncomputable section
namespace Polygon.Wave
open Module Filter Finset
open scoped Topology

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}

/-- The degree-`d` truncation of the jet after `X ↦ X/h`, multiplied by `h^d`. -/
def rescaled (d : ℕ) (a : ℝ → ℕ → E → ℝ) (h : ℝ) (x : E) :=
  ∑ j ∈ range (d+1), h^(d-j) * a h j x

omit [AddCommGroup E] [Module ℝ E] in
lemma rescaled_value {a : ℝ → ℕ → E → ℝ} {b : ℕ → E → ℝ}
    (h : ∀ j ≤ d, ∀ x, Tendsto (fun t => a t j x) (𝓝[>] 0) (𝓝 (b j x))) (x : E) :
    Tendsto (fun t => rescaled d a t x) (𝓝[>] 0) (𝓝 (b d x)) := by
  have ht : Tendsto (fun t => ∑ j ∈ range d, t^(d-j) * a t j x) (𝓝[>] 0) (𝓝 0) := by
    have he (j : ℕ) (hj : j ∈ range d) :
        Tendsto (fun t => t^(d-j) * a t j x) (𝓝[>] 0) (𝓝 0) := by
      have hlt := mem_range.mp hj
      have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa [zero_pow (Nat.sub_pos_of_lt hlt).ne'] using
        (h₀.pow (d-j)).mul (h j hlt.le x)
    simpa using tendsto_finsetSum (range d) he
  simpa only [rescaled, sum_range_succ, Nat.sub_self, pow_zero, one_mul, zero_add] using
    ht.add (h d le_rfl x)

/-- Only the highest coefficient survives any fixed linear test. -/
theorem rescaled_limit [FiniteDimensional ℝ E] (Λ : Dual ℝ (E → ℝ))
    {a : ℝ → ℕ → E → ℝ} {b : ℕ → E → ℝ} (ha : ∀ t, ∀ j ≤ d, Grid.Degree j (a t j))
    (hb : Grid.Degree d (b d))
    (h : ∀ j ≤ d, ∀ x, Tendsto (fun t => a t j x) (𝓝[>] 0) (𝓝 (b j x))) :
    Tendsto (fun t => Λ (rescaled d a t)) (𝓝[>] 0) (𝓝 (Λ (b d))) := by
  apply apply_limit Λ _ hb (rescaled_value h)
  intro t
  have hs (s : Finset ℕ) (hs : ∀ j ∈ s, j ≤ d) :
      Grid.Degree d (fun x => ∑ j ∈ s, t^(d-j) * a t j x) := by
    induction s using Finset.induction_on with
    | empty => simp only [sum_empty]; exact .const _ _
    | @insert i s hi ih =>
      simp only [sum_insert hi]
      have hd := hs i (mem_insert_self _ _)
      exact .add (.scale _ (degree_mono (ha t i hd) hd))
        (ih fun j hj => hs j (mem_insert_of_mem hj))
  exact hs _ (fun j hj => Nat.le_of_lt_succ (mem_range.mp hj))

variable {Γ : Type*} [Fintype Γ] (W : Γ → ℝ) (ξ : Γ → Dual ℝ E)

def moment (d : ℕ) (x : E) := ∑ γ, W γ * (ξ γ x)^d

lemma moment_degree (d : ℕ) : Grid.Degree d (moment W ξ d) :=
  degree_sum univ (fun γ x => W γ * (ξ γ x)^d)
    (fun γ => .scale _ (power_degree d (ξ γ)))

lemma apply_moment (Λ : Dual ℝ (E → ℝ)) (d : ℕ) :
    Λ (moment W ξ d) = ∑ γ, W γ * symbol Λ d (ξ γ) := by
  have he : moment W ξ d = ∑ γ, W γ • power d (ξ γ) := by
    funext x
    simp [moment, Finset.sum_apply, power]
  rw [he, map_sum]
  simp only [map_smul, smul_eq_mul, symbol]

end Polygon.Wave

