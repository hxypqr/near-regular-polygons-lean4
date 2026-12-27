import Polygon.WaveMirror
import Polygon.HeatSpan

/-! An explicit way to build the spectral transfer used by the wave proof.
For a smooth test the weights on each cluster are the derivatives of the test
multiplied by the signs that were absorbed into the heat coefficients. -/
noncomputable section
namespace Polygon.Wave
open Module Filter Finset Topology
variable {E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    {k d n : ℕ} {P : Presentation E U k} {a : ℝ → U} (D : HeatSpan.Expansion a k)

def tests (m : ℕ) (w : ℕ → ℕ → ℝ) : U :=
  ∑ i ∈ range m, ∑ r ∈ range (k+1), w i r • D.v i r

lemma tests_mem (m : ℕ) (w : ℕ → ℕ → ℝ) :
    tests D m w ∈ Submodule.span ℝ (a '' Set.Ioi 0) := by
  let S := Submodule.span ℝ (a '' Set.Ioi 0)
  apply S.sum_mem
  intro i _
  exact S.sum_mem fun r hr => S.smul_mem _ (D.coefficients i r (Nat.le_of_lt_succ (mem_range.mp hr)))

/-- Projected Taylor formula for a compactly supported spectral multiplier.
The cutoff m may grow as the spectral band moves out. -/
def TaylorFormula (P : Presentation E U k) (B : ℝ → E → ℝ) (d : ℕ) : Prop :=
  ∀ᶠ h in 𝓝[>] (0:ℝ), ∃ m w, P.project (jet k (trial d B h)) = tests D m w

lemma transfer {B : ℝ → E → ℝ} (h : TaylorFormula D P B d) : Transfer P a B d := by
  filter_upwards [h] with t ht
  obtain ⟨m,w,hw⟩ := ht
  rw [hw]
  exact tests_mem D m w

structure SpectralFamily (P : Presentation E U k) (d : ℕ) where
  count : ℕ
  weight : Fin count → ℝ
  covector : Fin count → Dual ℝ E
  trace : ℝ → E → ℝ
  band : Band
  loss : ℝ
  estimates : Estimates trace weight covector band d loss
  formula : TaylorFormula D P trace d

def SpectralFamily.toInput (F : SpectralFamily D P d) : Input P a d :=
  ⟨F.count,F.weight,F.covector,F.trace,F.band,F.loss,F.estimates,transfer D F.formula⟩

variable [NeZero n] {M : Mirror.Edges n E}

def spectralSpan (P : Presentation E U k) (d : ℕ) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range (fun F : SpectralFamily D P d => (F.toInput D).value))

theorem spectralSpan_le : spectralSpan D P d ≤ cycleSpan P a d := by
  rw [spectralSpan, Submodule.span_le]
  rintro _ ⟨F,rfl⟩
  exact Submodule.subset_span ⟨F.toInput D,rfl⟩

def TraceIsolation (P : Presentation E U k) (M : Mirror.Edges n E) (d : ℕ) : Prop :=
  ∃ c : Configuration M d, ∀ choice, P.project (power d (c.total choice)) ∈ spectralSpan D P d

theorem trace_isolated (h : TraceIsolation D P M d) : Isolated P a M d := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun choice => spectralSpan_le D (hc choice)⟩

theorem rank_from_traces [FiniteDimensional ℝ E] (hn : 5 ≤ n) (h₆ : n ≠ 6)
    (hc : P.project 1 = 0) (h : ∀ j, 0 < j → j ≤ k → TraceIsolation D P M j) :
    Submodule.span ℝ (a '' Set.Ioi 0) = ⊤ :=
  positive_rows hn h₆ hc (fun j hj hk => trace_isolated D (h j hj hk))

end Polygon.Wave
