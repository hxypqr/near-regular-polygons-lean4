import Polygon.WavePolynomial

/-! Group averaging and passage to a quotient of invariant jets. -/
noncomputable section
namespace Polygon.Wave
open Module Finset

variable {E U G : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup U] [Module ℝ U]
    [Group G] (ρ : G →* (E ≃ₗ[ℝ] E)) {k : ℕ}

/-- Polynomial functions fixed by the parameter group. -/
def invariantJets (k : ℕ) : Submodule ℝ (E → ℝ) where
  carrier := {f | Grid.Degree k f ∧ ∀ g : G, f ∘ ρ g = f}
  zero_mem' := ⟨Grid.Degree.const k 0,fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf,hf'⟩ ⟨hg,hg'⟩
    refine ⟨.add hf hg, fun s => ?_⟩
    change f ∘ ρ s + g ∘ ρ s = f + g
    rw [hf', hg']
  smul_mem' := by
    rintro r f ⟨hf,hf'⟩
    refine ⟨.scale r hf, fun s => ?_⟩
    change r • (f ∘ ρ s) = r • f
    rw [hf']

variable [Fintype G]

/-- Reynolds operator on functions. -/
def average : (E → ℝ) →ₗ[ℝ] (E → ℝ) where
  toFun f := (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f ∘ ρ g
  map_add' f g := by
    change (Fintype.card G : ℝ)⁻¹ • (∑ a : G, (f ∘ ρ a + g ∘ ρ a)) = _
    rw [sum_add_distrib, smul_add]
  map_smul' r f := by
    change (Fintype.card G : ℝ)⁻¹ • ∑ a : G, r • (f ∘ ρ a) = _
    rw [← Finset.smul_sum, smul_comm]
    rfl

lemma average_precomp (f : E → ℝ) (s : G) :
    average ρ (f ∘ ρ s) = average ρ f := by
  have he : (∑ g : G, (f ∘ ρ s) ∘ ρ g) = ∑ g : G, f ∘ ρ g := by
    refine Fintype.sum_equiv (Equiv.mulLeft s) _ _ ?_
    intro g
    change (f ∘ ρ s) ∘ ρ g = f ∘ ρ (s*g)
    rw [map_mul]
    rfl
  exact congrArg (fun v => (Fintype.card G : ℝ)⁻¹ • v) he

lemma average_fixed (f : invariantJets ρ k) : average ρ f.val = f.val := by
  have hp : (Fintype.card G : ℝ) ≠ 0 := by positivity
  change (Fintype.card G : ℝ)⁻¹ • ∑ g : G, f.val ∘ ρ g = f.val
  simp only [f.property.2, sum_const, card_univ, ← Nat.cast_smul_eq_nsmul ℝ, inv_smul_smul₀ hp]

/-- Every quotient of invariant jets admits a linear presentation on all functions
that agrees with the quotient map on invariant jets and is invariant under pullback. -/
theorem presentation_of_quotient (Q : invariantJets ρ k →ₗ[ℝ] U) (hq : Function.Surjective Q) :
    ∃ P : Presentation E U k,
      (∀ f : invariantJets ρ k, P.project f.val = Q f) ∧
      (∀ f : E → ℝ, ∀ s : G, P.project (f ∘ ρ s) = P.project f) := by
  obtain ⟨A,hA⟩ := Q.exists_extend
  have ha (f : invariantJets ρ k) : (A.comp (average ρ)) f.val = Q f := by
    rw [LinearMap.comp_apply, average_fixed]
    exact DFunLike.congr_fun hA f
  have hc : ∀ y, ∃ f, Grid.Degree k f ∧ (A.comp (average ρ)) f = y := by
    intro y
    obtain ⟨f,rfl⟩ := hq y
    exact ⟨f.val, f.property.1, ha f⟩
  refine ⟨⟨A.comp (average ρ),hc⟩,ha,?_⟩
  intro f s
  exact congrArg A (average_precomp ρ f s)

omit [Fintype G] in
theorem symbol_invariant (P : Presentation E U k)
    (h : ∀ f : E → ℝ, ∀ s : G, P.project (f ∘ ρ s) = P.project f)
    (L : Dual ℝ U) (d : ℕ) (ξ : Dual ℝ E) (s : G) :
    symbol (L.comp P.project) d (ξ.comp (ρ s).toLinearMap) =
      symbol (L.comp P.project) d ξ :=
  congrArg L (h (power d ξ) s)

end Polygon.Wave

