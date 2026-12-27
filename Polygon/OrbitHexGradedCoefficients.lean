import Polygon.OrbitHexGradedWave
import Polygon.OrbitHexGradedMatrix

/-! The finite coefficient formulas use only physical evaluations on
real marked displacements.  No choice of expansion is required. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark OrbitFactor Dihedral DihedralGroup Module Finset Concrete
open scoped ComplexConjugate

def freq (j : Var) := if positive j then wt j else -wt j

lemma freq_ne : ∀ j, freq j ≠ 1 := by decide
lemma freq_zero : ∀ j, freq j = 0 ↔ j = 0 := by decide
lemma freq_pair : ∀ j k, freq k = freq j ↔ k = j ∨ k = σ j := by decide
lemma other : ∀ j : Var, j ≠ 0 → σ j ≠ j := by decide

lemma Y_wave (w : Z) (u : ℂ) (hw : w ≠ 1) (hu : w = 0 → u.im = 0) (k : Var) :
    Y k (wave w u hw hu) = if freq k = w then (if positive k then u else conj u) else 0 := by
  rw [Y,freq]
  split
  · exact wave_mode _ _ _ _ _
  · change mode (-wt k) (ρ (sr 0) (wave w u hw hu)) = _
    rw [mode_ref,wave_mode]
    split <;> simp

def radial : V := wave 0 1 (by decide) (by simp)

def axis (j : Var) (u : ℂ) (hj : j ≠ 0) : V :=
  wave (freq j) u (freq_ne j) (fun h => False.elim (hj ((freq_zero j).mp h)))

lemma radial_eval (c : Var → ℂ) : (∑ k, c k * Y k radial) = c 0 := by
  simp only [radial,Y_wave,freq_zero,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  simp

lemma axis_eval (j : Var) (u : ℂ) (hj : j ≠ 0) (c : Var → ℂ) :
    (∑ k, c k * Y k (axis j u hj)) =
    c j * (if positive j then u else conj u) +
      c (σ j) * (if positive j then conj u else u) := by
  have he (k : Var) : c k * Y k (axis j u hj) =
      (if k = j then c j * (if positive j then u else conj u) else 0) +
      (if k = σ j then c (σ j) * (if positive j then conj u else u) else 0) := by
    simp only [axis,Y_wave,freq_pair]
    by_cases h : k = j
    · subst k; simp [(other j hj).symm]
    by_cases h' : k = σ j
    · subst k; cases hq : positive j <;> simp [other j hj,positive_flip hj,hq]
    simp [h,h']
  simp only [he,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

def readCoeff (f : V → ℝ) (j : Var) : ℂ :=
  if hj : j = 0 then (f radial : ℂ) else
    ((f (axis j 1 hj) : ℂ) + (if positive j then -Complex.I else Complex.I) *
      f (axis j Complex.I hj))/2

theorem readCoeff_unique (f : V → ℝ) {c : Var → ℂ}
    (hc : ∀ x : V, (f x : ℂ) = ∑ k, c k * Y k x) : readCoeff f = c := by
  funext j
  rw [readCoeff]
  split
  · rename_i h; subst j; rw [hc,radial_eval]
  · rename_i hj
    rw [hc,hc,axis_eval,axis_eval]
    cases positive j <;> simp [Complex.conj_I] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring

def numbers : Coeffs := fun j o => readCoeff (Physical.value (trials j) o)

theorem numbers_eq : numbers = amplitudes := by
  funext j o
  exact readCoeff_unique _ (represented j o)

theorem numbers_represent : Represents numbers := numbers_eq.symm ▸ represented

variable {ι : Type} [Fintype ι] {A : Invariants 6 ι}
    {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

theorem finite_data (hb : Physical.Bounds hn hR) (hm : Specializes numbers) :
    EntryData hn hR A := Physical.data hb (arithmetic _ numbers_represent hm)

end Polygon.Hexagon.Graded

