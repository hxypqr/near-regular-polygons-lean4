import Polygon.Grid

/-! Construction of the functional's top homogeneous polynomial.  Polarization is
proved by extracting the linear coefficient of a one-variable binomial expansion. -/
noncomputable section
namespace Polygon.Wave
open Module Finset

variable {E U : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup U] [Module ℝ U]

def power (d : ℕ) (ξ : Dual ℝ E) : E → ℝ := fun x => (ξ x)^d

def symbol (Λ : Dual ℝ (E → ℝ)) (d : ℕ) (ξ : Dual ℝ E) := Λ (power d ξ)

lemma power_degree (d : ℕ) (ξ : Dual ℝ E) : Grid.Degree d (power d ξ) := by
  unfold power
  induction d with
  | zero => simp only [pow_zero]; exact .const _ _
  | succ d ih => simpa only [pow_succ'] using Grid.Degree.mul ξ ih

lemma symbol_homogeneous (Λ : Dual ℝ (E → ℝ)) (d : ℕ) (r : ℝ) (ξ : Dual ℝ E) :
    symbol Λ d (r • ξ) = r^d * symbol Λ d ξ := by
  have hp : power d (r • ξ) = r^d • power d ξ := by
    funext x
    simp [power, mul_pow]
  rw [symbol, hp, map_smul, smul_eq_mul, symbol]

def twist (Λ : Dual ℝ (E → ℝ)) (η : Dual ℝ E) : Dual ℝ (E → ℝ) :=
  Λ.comp (LinearMap.mulLeft ℝ (fun x => η x))

lemma twist_apply (Λ : Dual ℝ (E → ℝ)) (η : Dual ℝ E) (f : E → ℝ) :
    twist Λ η f = Λ (fun x => η x * f x) := rfl

open Polynomial in
lemma polarize {Λ : Dual ℝ (E → ℝ)} {d : ℕ}
    (h : ∀ ξ, symbol Λ (d+1) ξ = 0) (η ξ : Dual ℝ E) :
    symbol (twist Λ η) d ξ = 0 := by
  let g (j : ℕ) (x : E) := (η x)^j * (ξ x)^(d+1-j)
  let a (j : ℕ) := ((d+1).choose j : ℝ) * Λ (g j)
  let p : ℝ[X] := ∑ j ∈ range (d+2), C (a j) * X^j
  have hp : p = 0 := by
    apply Polynomial.funext
    intro r
    have he : power (d+1) (r • η + ξ) =
        ∑ j ∈ range (d+2), (↑((d+1).choose j) * r^j : ℝ) • g j := by
      funext x
      simp only [power, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        Finset.sum_apply, Pi.smul_apply, add_pow, mul_pow, g]
      apply sum_congr rfl
      intro j _
      ring
    rw [eval_zero, ← h (r • η + ξ), symbol, he, map_sum]
    simp only [p, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, map_smul, smul_eq_mul, a]
    apply sum_congr rfl
    intro j _
    ring
  have hz := congrArg (fun q : ℝ[X] => q.coeff 1) hp
  simp only [p, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero, sum_ite_eq, mem_range,
    show 1 < d+2 by omega, if_true] at hz
  have hc : ((d+1).choose 1 : ℝ) ≠ 0 := by rw [Nat.choose_one_right]; positivity
  have ht : Λ (g 1) = 0 := (mul_eq_zero.mp hz).resolve_left hc
  simpa only [symbol, twist_apply, power, g, pow_one, Nat.add_sub_cancel] using ht

/-- Vanishing on powers up to order `k` implies vanishing on all polynomials of that degree. -/
theorem powers_detect {k : ℕ} {f : E → ℝ} (hf : Grid.Degree k f)
    (Λ : Dual ℝ (E → ℝ)) (h : ∀ d ≤ k, ∀ ξ, symbol Λ d ξ = 0) : Λ f = 0 := by
  induction hf generalizing Λ with
  | const k b =>
    have he : (fun _ : E => b) = b • power 0 (0 : Dual ℝ E) := by ext; simp [power]
    rw [he, map_smul, show Λ (power 0 (0 : Dual ℝ E)) = 0 from h 0 (Nat.zero_le k) 0,
      smul_zero]
  | @add _ f g _ _ hf hg =>
    change Λ (f+g) = 0
    rw [map_add, hf Λ h, hg Λ h, add_zero]
  | scale b _ hf =>
    change Λ (b • _) = 0
    rw [map_smul, hf Λ h, smul_zero]
  | mul η _ hf =>
    apply hf (twist Λ η)
    intro d hd ξ
    exact polarize (h (d+1) (Nat.succ_le_succ hd)) η ξ

lemma degree_sum {ι V : Type*} [AddCommGroup V] [Module ℝ V] {k : ℕ}
    (s : Finset ι) (f : ι → V → ℝ) (h : ∀ i, Grid.Degree k (f i)) :
    Grid.Degree k (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact .const _ _
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact .add (h i) ih

theorem symbol_degree [FiniteDimensional ℝ E] (Λ : Dual ℝ (E → ℝ)) (d : ℕ) :
    Grid.Degree d (symbol Λ d) := by
  induction d generalizing Λ with
  | zero =>
    unfold symbol power
    simp only [pow_zero]
    exact .const _ _
  | succ d ih =>
    let b := Module.finBasis ℝ E
    have he (ξ : Dual ℝ E) : power (d+1) ξ =
        ∑ i, ξ (b i) • (fun x => b.coord i x * power d ξ x) := by
      funext x
      have hx := congrArg ξ (b.sum_repr x)
      rw [map_sum] at hx
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, power, pow_succ, ← mul_assoc]
      rw [← sum_mul]
      have he' : ∑ i, ξ (b i) * b.coord i x = ξ x := by
        rw [← hx]
        apply sum_congr rfl
        intro i _
        rw [map_smul, smul_eq_mul, mul_comm]
        rfl
      rw [he', mul_comm]
    have hz : symbol Λ (d+1) = fun ξ => ∑ i, Dual.eval ℝ E (b i) ξ *
        symbol (twist Λ (b.coord i)) d ξ := by
      funext ξ
      rw [symbol, he, map_sum]
      simp only [map_smul, smul_eq_mul, Dual.eval_apply, symbol, twist_apply]
    rw [hz]
    exact degree_sum univ _ (fun i => Grid.Degree.mul (Dual.eval ℝ E (b i)) (ih _))

/-- A presentation of the jet quotient. The linear map may include group averaging
and projection to the quotient by decomposable invariants. -/
structure Presentation (E U : Type*) [AddCommGroup E] [Module ℝ E] [AddCommGroup U]
    [Module ℝ U] (k : ℕ) where
  project : (E → ℝ) →ₗ[ℝ] U
  cover : ∀ y, ∃ f, Grid.Degree k f ∧ project f = y

variable {k : ℕ}

theorem Presentation.highest (P : Presentation E U k) {L : Dual ℝ U} (hL : L ≠ 0) :
    ∃ d ≤ k, (∃ ξ, symbol (L.comp P.project) d ξ ≠ 0) ∧
      ∀ j ≤ k, d < j → ∀ ξ, symbol (L.comp P.project) j ξ = 0 := by
  classical
  let s := (range (k+1)).filter fun j => ∃ ξ, symbol (L.comp P.project) j ξ ≠ 0
  have hs : s.Nonempty := by
    by_contra h
    apply hL
    ext y
    obtain ⟨f,hf,rfl⟩ := P.cover y
    apply powers_detect hf (L.comp P.project)
    intro d hd ξ
    by_contra hξ
    exact h ⟨d, mem_filter.mpr ⟨mem_range.mpr (by omega),ξ,hξ⟩⟩
  obtain ⟨hd,hp⟩ := mem_filter.mp (s.max'_mem hs)
  refine ⟨s.max' hs, Nat.le_of_lt_succ (mem_range.mp hd), hp, ?_⟩
  intro j hj hj' ξ
  by_contra hξ
  exact (not_le.mpr hj') (s.le_max' j (mem_filter.mpr ⟨mem_range.mpr (by omega),ξ,hξ⟩))

end Polygon.Wave

