import Polygon.WavePolynomial

/-! Sampling polynomial jets on a fixed finite set of directions. -/
noncomputable section
namespace Polygon.Wave
open Module Finset Filter
open scoped Topology

def jets (E : Type*) [AddCommGroup E] [Module ℝ E] (d : ℕ) :
    Submodule ℝ (E → ℝ) where
  carrier := {f | Grid.Degree d f}
  zero_mem' := Grid.Degree.const d 0
  add_mem' := fun hf hg => Grid.Degree.add hf hg
  smul_mem' := fun r _ hf => Grid.Degree.scale r hf

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {d : ℕ}

lemma degree_mono {k : ℕ} {f : E → ℝ} (hf : Grid.Degree d f) (h : d ≤ k) :
    Grid.Degree k f := by
  induction h with
  | refl => exact hf
  | step _ ih => exact ih.increase

variable [FiniteDimensional ℝ E]

abbrev Index (E : Type*) [AddCommGroup E] [Module ℝ E] (d : ℕ) :=
  Fin d → Option (Fin (finrank ℝ E))

def point (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (a : Index E d) : E := ∑ i, (a i).elim 0 (Module.finBasis ℝ E)

private lemma point_of_list (l : List E) (hl : l.length ≤ d)
    (hm : ∀ v ∈ l, v ∈ Set.range (Module.finBasis ℝ E)) :
    ∃ a : Index E d, point E a = l.sum := by
  induction l generalizing d with
  | nil => exact ⟨fun _ => none, by simp [point]⟩
  | cons v l ih =>
    cases d with
    | zero => simp at hl
    | succ d =>
      obtain ⟨i,rfl⟩ := hm v (by simp)
      obtain ⟨a,ha⟩ := ih (show l.length ≤ d by simpa using hl)
        (fun v hv => hm v (by simp [hv]))
      refine ⟨Fin.cons (some i) a, ?_⟩
      simp only [point, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Option.elim_some,
        List.sum_cons] at *
      rw [ha]

def sample (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (d : ℕ) : jets E d →ₗ[ℝ] (Index E d → ℝ) where
  toFun f a := f.val (point E a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma sample_kernel (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (d : ℕ) : (sample E d).ker = ⊥ := by
  apply eq_bot_iff.mpr
  intro f hf
  have he := LinearMap.mem_ker.mp hf
  have h (l : List E) (hl : l.length ≤ d)
      (hm : ∀ v ∈ l, v ∈ Set.range (Module.finBasis ℝ E)) : f.val (0+l.sum) = 0 := by
    obtain ⟨a,ha⟩ := point_of_list l hl hm
    rw [zero_add, ← ha]
    exact congrFun he a
  have hz := Grid.simplex (show Grid.Degree d f.val from f.property) h
  rw [Module.Basis.span_eq] at hz
  apply Subtype.ext
  funext z
  simpa using hz z Submodule.mem_top

/-- Any linear functional on polynomial jets factors through finite sampling. -/
theorem finite_samples (Λ : Dual ℝ (E → ℝ)) (d : ℕ) :
    ∃ μ : Dual ℝ (Index E d → ℝ), ∀ f : E → ℝ, Grid.Degree d f →
      μ (fun a => f (point E a)) = Λ f := by
  obtain ⟨g,hg⟩ := (sample E d).exists_leftInverse_of_injective (sample_kernel E d)
  refine ⟨(Λ.comp (jets E d).subtype).comp g, ?_⟩
  intro f hf
  let p : jets E d := ⟨f,hf⟩
  change Λ ((g.comp (sample E d)) p).val = Λ f
  rw [hg]
  rfl

/-- Pointwise convergence of jets of bounded degree is enough to test against
arbitrary linear functionals, without giving the whole function space a norm. -/
theorem apply_limit {α : Type*} {l : Filter α} {f : α → E → ℝ} {g : E → ℝ}
    (Λ : Dual ℝ (E → ℝ)) (hf : ∀ i, Grid.Degree d (f i)) (hg : Grid.Degree d g)
    (ht : ∀ x, Tendsto (fun i => f i x) l (𝓝 (g x))) :
    Tendsto (fun i => Λ (f i)) l (𝓝 (Λ g)) := by
  obtain ⟨μ,hμ⟩ := finite_samples Λ d
  have h : Tendsto (fun i (a : Index E d) => f i (point E a)) l (𝓝 (fun a => g (point E a))) :=
    tendsto_pi_nhds.mpr (fun a => ht _)
  have h' := (μ.continuous_of_finiteDimensional.tendsto _).comp h
  simp only [Function.comp_def, hμ g hg, fun i => hμ _ (hf i)] at h'
  exact h'

end Polygon.Wave

