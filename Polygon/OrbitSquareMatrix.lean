import Polygon.WaveRates

/-! The squared half-splitting of a real symmetric pair is a polynomial
in the matrix entries. The characteristic polynomial records multiplicity,
so the result also holds at collisions and permits either labeling. -/

noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology Set
open scoped ContDiff

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def h (M : Mat) := (M 0 0 - M 1 1) / 2

def a (M : Mat) := M 0 1

def value (M : Mat) := h M ^ 2 + a M ^ 2

def splitting (u v : ℝ) := ((u-v)/2)^2

open Polynomial in
def Spectrum (M : Mat) (u v : ℝ) : Prop :=
  M.charpoly = (X - C u) * (X - C v)

variable {M : Mat} {u v : ℝ}

theorem Spectrum.trace_det (he : Spectrum M u v) :
    M.trace = u + v ∧ M.det = u * v := by
  rw [Spectrum, Matrix.charpoly_fin_two] at he
  have h₀ := congrArg (Polynomial.eval 0) he
  have h₁ := congrArg (Polynomial.eval 1) he
  simp at h₀ h₁
  exact ⟨by linarith, by linarith⟩

theorem Spectrum.formula (he : Spectrum M u v) (hs : M.IsSymm) :
    splitting u v = value M := by
  have ⟨ht,hd⟩ := he.trace_det
  have heq : value M = M.trace^2 / 4 - M.det := by
    rw [value, h, a, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two, hs.apply 0 1]
    simp only [Matrix.diag_apply]
    ring
  rw [heq, ht, hd, splitting]
  ring

open Polynomial in
theorem of_charpoly (hs : M.IsSymm)
    (he : M.charpoly = (X - C u) * (X - C v)) :
    ((u-v)/2)^2 = ((M 0 0 - M 1 1)/2)^2 + M 0 1 ^ 2 :=
  Spectrum.formula he hs

lemma collision (hs : M.IsSymm) (he : Spectrum M u u) :
    h M = 0 ∧ a M = 0 := by
  have hz := he.formula hs
  rw [splitting, value, sub_self, zero_div, zero_pow (by decide : 2 ≠ 0)] at hz
  constructor <;> nlinarith [sq_nonneg (h M), sq_nonneg (a M)]

theorem hermitian (hs : M.IsHermitian) :
    splitting (hs.eigenvalues 0) (hs.eigenvalues 1) = value M := by
  have he : Spectrum M (hs.eigenvalues 0) (hs.eigenvalues 1) := by
    rw [Spectrum, hs.charpoly_eq, Fin.prod_univ_two]
    rfl
  apply he.formula
  ext i j
  simpa using hs.apply i j

section Family

variable {V : Type} [NormedAddCommGroup V]
  {B : V → Mat} {r s : V → ℝ} {x : V}

/-- A local spectral representation. No continuity of the labels is used. -/
def Family (B : V → Mat) (r s : V → ℝ) (x : V) : Prop :=
  ∀ᶠ y in 𝓝 x, (B y).IsSymm ∧ Spectrum (B y) (r y) (s y)

def discriminant (r s : V → ℝ) (x : V) := splitting (r x) (s x)

theorem Family.formula (he : Family B r s x) :
    discriminant r s =ᶠ[𝓝 x] (h ∘ B) * (h ∘ B) + (a ∘ B) * (a ∘ B) := by
  filter_upwards [he] with y hy
  simpa only [discriminant, Pi.add_apply, Pi.mul_apply, Function.comp_apply, value, sq]
    using hy.2.formula hy.1

theorem Family.collision (he : Family B r s x) (hc : r x = s x) :
    h (B x) = 0 ∧ a (B x) = 0 := by
  obtain ⟨hs,hh⟩ := he.self_of_nhds
  rw [hc] at hh
  exact MatrixSplit.collision hs hh

variable [NormedSpace ℝ V]

theorem Family.contDiffAt {k : WithTop ℕ∞} (he : Family B r s x)
    (hd : ∀ i j, ContDiffAt ℝ k (fun y => B y i j) x) :
    ContDiffAt ℝ k (discriminant r s) x := by
  have hh : ContDiffAt ℝ k (h ∘ B) x := ((hd 0 0).sub (hd 1 1)).div_const _
  have ha : ContDiffAt ℝ k (a ∘ B) x := hd 0 1
  exact ((hh.mul hh).add (ha.mul ha)).congr_of_eventuallyEq he.formula

theorem Family.analyticAt (he : Family B r s x)
    (hd : ∀ i j, AnalyticAt ℝ (fun y => B y i j) x) :
    AnalyticAt ℝ (discriminant r s) x :=
  (he.contDiffAt (k := ω) (fun i j => (hd i j).contDiffAt)).analyticAt

end Family
end Polygon.Square.MatrixSplit
