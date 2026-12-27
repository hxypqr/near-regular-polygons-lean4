import Polygon.OrbitSquareDimensionUpper

/-! # The square has exactly seven indecomposable invariant classes

Seven pairs of points witness irredundancy. The pair (5,0), (3,4)
keeps the sum of the two squares fixed while changing the square of
their difference. Homogeneity then gives independence modulo products.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
namespace Quad
open OrbitMetric Module

private lemma not_skipped {V κ : Type} [NormedAddCommGroup V]
    {p : κ → V → ℝ} {i : κ} (x y : V) (he : p i x ≠ p i y)
    (ho : ∀ j, j ≠ i → p j x = p j y) : p i ∉ skip p i := by
  have hs (f : V → ℝ) (hf : f ∈ skip p i) : f x = f y := by
    unfold skip at hf
    induction hf using Algebra.adjoin_induction with
    | mem _ h =>
      obtain ⟨j,hj,rfl⟩ := h
      exact ho j hj
    | algebraMap _ => rfl
    | add _ _ _ _ h k => rw [Pi.add_apply,Pi.add_apply,h,k]
    | mul _ _ _ _ h k => rw [Pi.mul_apply,Pi.mul_apply,h,k]
  exact fun h => he (hs _ h)

private lemma pair (i : Fin 7) (x y : Params)
    (he : generators i (chart x) ≠ generators i (chart y))
    (ho : ∀ j, j ≠ i → generators j (chart x) = generators j (chart y)) :
    generators i ∉ skip generators i :=
  not_skipped (chart x) (chart y) he ho

set_option maxHeartbeats 1500000 in
theorem irredundant (i : Fin 7) : generators i ∉ skip generators i := by
  fin_cases i
  · apply pair 0 ![1,0,0,0,0] ![0,0,0,0,0]
    · simp [generators_chart]
    · intro j hj
      fin_cases j <;> first | exact (hj rfl).elim | (simp [generators_chart])
  · apply pair 1 ![0,0,0,1,1] ![0,0,0,0,0]
    · simp [generators_chart]
    · intro j hj
      fin_cases j <;> first | exact (hj rfl).elim | (simp [generators_chart])
  · apply pair 2 ![0,1,0,0,0] ![0,0,0,0,0]
    · simp [generators_chart]
    · intro j hj
      fin_cases j <;> first | exact (hj rfl).elim | (simp [generators_chart])
  · apply pair 3 ![0,1,0,1,0] ![0,-1,0,1,0]
    · simp [generators_chart]
      norm_num
    · intro j hj
      fin_cases j <;> first | exact (hj rfl).elim | (simp [generators_chart])
  · apply pair 4 ![0,0,0,5,0] ![0,0,0,3,4]
    · simp [generators_chart]
      norm_num
    · intro j hj
      fin_cases j <;> first | exact (hj rfl).elim | (simp [generators_chart] <;> norm_num)
  · apply pair 5 ![0,0,1,0,0] ![0,0,0,0,0]
    · simp [generators_chart]
    · intro j hj
      fin_cases j <;> first | exact (hj rfl).elim | (simp [generators_chart])
  · apply pair 6 ![0,0,1,1,1] ![0,0,-1,1,1]
    · simp [generators_chart]
      norm_num
    · intro j hj
      fin_cases j <;> first | exact (hj rfl).elim | (simp [generators_chart])

theorem degrees : Degrees generators 4 := by
  intro i
  refine ⟨(![1,2,2,3,4,2,3] : Fin 7 → ℕ) i,by fin_cases i <;> decide,?_⟩
  intro r x
  obtain ⟨t,rfl⟩ := chart.surjective x
  rw [← map_smul,generators_chart,generators_chart]
  fin_cases i <;> simp <;> ring

theorem independent : Independent generators :=
  independent_of_irredundant degrees irredundant

theorem lower {ι : Type} [Fintype ι] (A : Invariants 4 ι) :
    7 ≤ finrank ℝ (Row ι) := by
  obtain ⟨J⟩ := independent.projection
  have h := Tri.upper J A.p (adjoin_eq A).symm
  rwa [Tri.row_card,Fintype.card_fin,← Tri.row_card (ι:=ι)] at h

end Quad
open Module

theorem Invariants.square_dimension {ι : Type} [Fintype ι] (A : Invariants 4 ι) :
    finrank ℝ (Row ι) = 7 :=
  le_antisymm (Quad.upper A) (Quad.lower A)

theorem selected_square_dimension (hn : 3 ≤ 4) :
    finrank ℝ (Row (Dihedral.selected hn)) = 7 :=
  (Dihedral.invariants hn).square_dimension

end OrbitFactor
end Polygon
