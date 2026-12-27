import Polygon.WaveMoment
import Polygon.MirrorMoment

/-! Constructing the mirror experiment from a quotient of polynomial jets.
The remaining isolation input is a statement about the span of projected
cycle moments, independent of any annihilating functional. -/
noncomputable section
namespace Polygon.Wave
open Module Mirror

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [AddCommGroup U] [Module ℝ U] {k d n : ℕ}

/-- A finite cycle family together with its scalar spectral test and estimates. -/
structure Input (P : Presentation E U k) (a : ℝ → U) (d : ℕ) where
  count : ℕ
  weight : Fin count → ℝ
  covector : Fin count → Dual ℝ E
  trace : ℝ → E → ℝ
  band : Band
  loss : ℝ
  estimates : Estimates trace weight covector band d loss
  transfer : Transfer P a trace d

variable {P : Presentation E U k} {a : ℝ → U}

def Input.value (C : Input P a d) : U := P.project (moment C.weight C.covector d)

def cycleSpan (P : Presentation E U k) (a : ℝ → U) (d : ℕ) : Submodule ℝ U :=
  Submodule.span ℝ (Set.range (fun C : Input P a d => C.value))

/-- Identification by symmetry suffices when all contributing cycles are
in one orbit and the total weight is nonzero. -/
lemma Input.of_orbit (C : Input P a d) {G : Type*} [Group G] (ρ : G →* (E ≃ₗ[ℝ] E))
    (hp : ∀ f : E → ℝ, ∀ s : G, P.project (f ∘ ρ s) = P.project f)
    (η : Dual ℝ E)
    (horbit : ∀ i, ∃ g, C.covector i = η.comp (ρ g).toLinearMap)
    (hw : ∑ i, C.weight i ≠ 0) :
    P.project (power d η) ∈ cycleSpan P a d := by
  have h : C.value = (∑ i, C.weight i) • P.project (power d η) := by
    have he : moment C.weight C.covector d =
        ∑ i, C.weight i • power d (C.covector i) := by
      funext x
      simp [moment, power, Finset.sum_apply]
    rw [Input.value, he, map_sum, Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨g,hg⟩ := horbit i
    rw [map_smul, hg]
    exact congrArg (fun y => C.weight i • y) (hp (power d η) g)
  exact ((cycleSpan P a d).smul_mem_iff hw).mp
    (h ▸ (show C.value ∈ cycleSpan P a d from Submodule.subset_span ⟨C,rfl⟩))

variable [NeZero n]

structure Configuration (D : Edges n E) (d : ℕ) where
  u : ℝ
  generic : Generic u
  r : ℕ
  copies : d ≤ r
  w : Dual ℝ E
  transverse : D.Transverse w

variable {D : Edges n E}

def Configuration.total (c : Configuration D d) (choice : Fin c.r → Site n → ℤ) :=
  Copies.total (D.setting c.u) c.w choice

def Isolated (P : Presentation E U k) (a : ℝ → U) (D : Edges n E) (d : ℕ) : Prop :=
  ∃ c : Configuration D d, ∀ choice, P.project (power d (c.total choice)) ∈ cycleSpan P a d

variable [FiniteDimensional ℝ E]

theorem kill_cycles {L : Dual ℝ U} (hd : d ≤ k)
    (ht : ∀ j ≤ k, d < j → ∀ ξ, symbol (L.comp P.project) j ξ = 0)
    (hl : ∀ t, 0 < t → L (a t) = 0) : cycleSpan P a d ≤ L.ker := by
  rw [cycleSpan, Submodule.span_le]
  rintro _ ⟨C,rfl⟩
  have h := moment_vanishing C.estimates C.transfer hd ht hl
  rw [← apply_moment] at h
  exact h

/-- The degree, homogeneous polynomial, and detection property are constructed
from the highest order detected by the functional. -/
theorem experiment (h : ∀ d ≤ k, Isolated P a D d) (L : Dual ℝ U) (hL : L ≠ 0) :
    ∃ X : Experiment D L, X.Identities a := by
  obtain ⟨d, hd, ⟨ξ,hξ⟩, ht⟩ := P.highest hL
  obtain ⟨c,hc⟩ := h d hd
  let X : Experiment D L := {
    d := d
    H := symbol (L.comp P.project) d
    degree := symbol_degree _ _
    homogeneous := symbol_homogeneous _ _
    detects := fun hz => (hξ (hz ξ)).elim
    u := c.u
    generic := c.generic
    r := c.r
    copies := c.copies
    w := c.w
    transverse := c.transverse }
  refine ⟨X, ?_⟩
  intro hl choice
  rw [string_sum]
  exact kill_cycles hd ht hl (hc choice)

/-- Heat rank from independent-string isolation of the projected moments. -/
theorem heat_rows_of_isolation (hn : 5 ≤ n) (h₆ : n ≠ 6)
    (h : ∀ d ≤ k, Isolated P a D d) :
    Submodule.span ℝ (a '' Set.Ioi 0) = ⊤ := by
  choose X hX using experiment h
  exact Mirror.heat_span hn h₆ a X hX

/-- For the unreduced jet space keep constants as separate observations.
Only positive-degree cycle families are needed in this version. -/
theorem span_with_constants (hn : 5 ≤ n) (h₆ : n ≠ 6)
    (h : ∀ d, 0 < d → d ≤ k → Isolated P a D d) :
    Submodule.span ℝ (insert (P.project 1) (a '' Set.Ioi 0)) = ⊤ := by
  by_contra hspan
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hspan)
  have hc : L (P.project 1) = 0 := hker (Submodule.subset_span (Set.mem_insert _ _))
  have hl (t : ℝ) (ht : 0 < t) : L (a t) = 0 :=
    hker (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨t,ht,rfl⟩))
  obtain ⟨d,hd,⟨η,hη⟩,ht⟩ := P.highest hL
  have hp : 0 < d := by
    by_contra! he
    have hd₀ : d = 0 := by omega
    have hz : power d η = 1 := by funext x; simp [power,hd₀]
    exact hη (by rw [symbol,hz]; exact hc)
  obtain ⟨c,hc'⟩ := h d hp hd
  apply hη
  apply Mirror.interpolate hn h₆ c.generic c.transverse (symbol_degree _ _) c.copies
    (symbol_homogeneous _ _)
  intro choice
  exact kill_cycles hd ht hl (hc' choice)

theorem positive_rows (hn : 5 ≤ n) (h₆ : n ≠ 6) (hc : P.project 1 = 0)
    (h : ∀ d, 0 < d → d ≤ k → Isolated P a D d) :
    Submodule.span ℝ (a '' Set.Ioi 0) = ⊤ := by
  have ht := span_with_constants hn h₆ h
  simpa [hc, Submodule.span_insert] using ht

end Polygon.Wave

