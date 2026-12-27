import Polygon.WaveMirrorResidue
import Polygon.WaveMirrorChord

/-! Isolating the intended covector by the final double residue.  The input
is the relation after the nested side residues and the first side-side
residue. Enumerating the paths and deriving this relation are separate steps. -/
noncomputable section
namespace Polygon.Wave
open Module Filter Real
open scoped Topology

variable {E U Γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [AddCommGroup U] [Module ℝ U] [Fintype Γ] {k d : ℕ}
  {P : Presentation E U k} {a : ℝ → U}

/-- The explicit last pair of weights after all side strings have been compressed. -/
def lastWeight (β A M u : ℝ) (positive : Γ → Prop) [DecidablePred positive]
    (g : ℝ → Γ → ℝ) (t : ℝ) (γ : Γ) : ℝ :=
  g t γ * Pole.chord β A M u (if positive γ then 1/2 else -1/2) t

theorem double_residue {β A M u : ℝ}
    (hM : β*M = π) (hβ : 0 < β) (hs : sin β ≠ 0)
    (h₀ : cos (β*(u+1+u)) ≠ cos β) (h₁ : cos (β*(u+1+1+(u+1))) ≠ cos β)
    (h₂ : cos (β*(u+1+(u+1))) ≠ cos β)
    {positive : Γ → Prop} [DecidablePred positive]
    {g : ℝ → Γ → ℝ} {ξ : ℝ → Γ → Dual ℝ E} {v : Γ → ℝ} {η : Γ → Dual ℝ E}
    (hm : ∀ᶠ t in 𝓝[≠] (0:ℝ), P.project
      (moment (lastWeight β A M u positive g t) (ξ t) d) ∈ cycleSpan P a d)
    (hg : ∀ γ, Tendsto (fun t => g t γ) (𝓝[≠] 0) (𝓝 (v γ)))
    (hx : ∀ γ x, Tendsto (fun t => ξ t γ x) (𝓝[≠] 0) (𝓝 (η γ x))) :
    P.project (moment (fun γ => if positive γ then v γ * (Pole.residue β A)^2 else 0) η d)
      ∈ cycleSpan P a d := by
  apply residue_regular (c := fun t => t^2) hm _ hx
  intro γ
  by_cases h : positive γ
  · rw [if_pos h]
    apply ((hg γ).mul (Pole.chord_double (A := A) hM hβ hs h₀ h₁)).congr'
    filter_upwards with t
    rw [lastWeight, if_pos h]
    ring
  · rw [if_neg h]
    have ht := (hg γ).mul (Pole.chord_other (A := A) hM hβ hs h₂)
    rw [mul_zero] at ht
    apply ht.congr'
    filter_upwards with t
    rw [lastWeight, if_neg h]
    ring

/-- A witness for the final compression of two strings to a prescribed target.
Only the leading coefficients of the remaining regular factors and the orbit
identification of the surviving placements are needed. -/
structure FinalResidue (P : Presentation E U k) (a : ℝ → U) (d : ℕ) (ζ : Dual ℝ E) where
  count : ℕ
  β : ℝ
  A : ℝ
  M : ℝ
  u : ℝ
  scale : β*M = π
  beta_pos : 0 < β
  sine : sin β ≠ 0
  nonzero : A ≠ 0
  generic₀ : cos (β*(u+1+u)) ≠ cos β
  generic₁ : cos (β*(u+1+1+(u+1))) ≠ cos β
  generic₂ : cos (β*(u+1+(u+1))) ≠ cos β
  survivors : Finset (Fin count)
  regular : ℝ → Fin count → ℝ
  path : ℝ → Fin count → Dual ℝ E
  leading : Fin count → ℝ
  limiting : Fin count → Dual ℝ E
  relation : ∀ᶠ t in 𝓝[≠] (0:ℝ), P.project
    (moment (lastWeight β A M u (fun i => i ∈ survivors) regular t) (path t) d) ∈
      cycleSpan P a d
  weight_limit : ∀ i, Tendsto (fun t => regular t i) (𝓝[≠] 0) (𝓝 (leading i))
  covector_limit : ∀ i x, Tendsto (fun t => path t i x) (𝓝[≠] 0) (𝓝 (limiting i x))
  sign : ∃ c : ℝ, (∀ γ ∈ survivors, 0 ≤ c*leading γ) ∧ ∃ γ ∈ survivors, 0 < c*leading γ
  projected : ∀ γ ∈ survivors, P.project (power d (limiting γ)) = P.project (power d ζ)

theorem FinalResidue.isolate {ζ : Dual ℝ E} (R : FinalResidue P a d ζ) :
    P.project (power d ζ) ∈ cycleSpan P a d := by
  have h := double_residue R.scale R.beta_pos R.sine R.generic₀ R.generic₁ R.generic₂
    R.relation R.weight_limit R.covector_limit
  apply collapse h
  · intro γ hγ
    exact R.projected γ (by by_contra hh; simp [hh] at hγ)
  · obtain ⟨c,hc,γ,hγ,hγ'⟩ := R.sign
    have hp := sq_pos_of_ne_zero (Pole.residue_ne_zero R.beta_pos R.sine R.nonzero)
    apply same_sign_sum (c := c)
    · intro i
      by_cases hi : i ∈ R.survivors
      · rw [if_pos hi, ← mul_assoc]
        exact mul_nonneg (hc i hi) hp.le
      · simp [hi]
    · exact ⟨γ, by rw [if_pos hγ, ← mul_assoc]; exact mul_pos hγ' hp⟩

theorem isolated_of_final {n : ℕ} [NeZero n] {D : Mirror.Edges n E} (c : Configuration D d)
    (h : ∀ choice, Nonempty (FinalResidue P a d (c.total choice))) :
    Isolated P a D d := by
  refine ⟨c,fun choice => ?_⟩
  obtain ⟨R⟩ := h choice
  exact R.isolate

end Polygon.Wave

