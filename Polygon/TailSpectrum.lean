import Polygon.TailColumns
import Polygon.TailSimilarity
import Polygon.TailFibers

/-! A real-domain resolvent in any boundedly similar eigenbasis gives
the required trace on the two lines. -/
noncomputable section
namespace Polygon.Tail
open ContinuousLinearMap
open scoped InnerProductSpace

def velocity (q : Bool) : ℂ := if q then lo else hi

def row (q : Bool) (s : ℝ) : Rays →L[ℂ] ℂ :=
  (BoundedContinuousFunction.evalCLM ℂ s).comp
    (if q then ContinuousLinearMap.fst ℂ Profile Profile else ContinuousLinearMap.snd ℂ Profile Profile)

def matrix (q : Bool) (s : ℝ) (F : Fibers) : HS := if q then F.1 s else F.2 s

lemma row_pair (q : Bool) (s : ℝ) (F : Fibers) :
    row q s (pairedTrace F F) = tracePair (matrix q s F) (matrix q s F) := by
  cases q <;> rfl

lemma row_column (q : Bool) (s : ℝ) {a : ℝ} (ha : a ≠ 0) :
    row q s (column a) = (shift (velocity q) a s)⁻¹ ^ 2 := by
  rw [inv_pow,← one_div]
  cases q
  · exact entry_apply hi_on ha s
  · exact entry_apply lo_on ha s

lemma along_line (K : Body) {H : ℝ} (h : ∀ j, eigen K j ≠ H) (q : Bool) (s : ℝ) :
    HasSum (fun j => (shift (velocity q) (eigen K j-H) s)⁻¹ ^ 2)
      (row q s (resolvent K H)) := by
  have he := (summable_columns K H).hasSum.mapL (row q s)
  exact he.congr_fun fun j => (row_column q s (sub_ne_zero.mpr (h j))).symm

structure Diagonalizes (X : HS) (d : ℕ → ℂ) where
  E : Type
  [addE : NormedAddCommGroup E]
  [innerE : InnerProductSpace ℂ E]
  [completeE : CompleteSpace E]
  b : HilbertBasis ℕ ℂ E
  U : E ≃L[ℂ] E
  D : E →L[ℂ] E
  entries : ∀ i j, X (i,j) = ⟪b i,D (b j)⟫_ℂ
  spectral : ∀ j, D (U (b j)) = d j • U (b j)

attribute [instance] Diagonalizes.addE Diagonalizes.innerE Diagonalizes.completeE

def Spectrum (K : Body) (H : ℝ) (F : Fibers) : Prop :=
  ∀ q s, Nonempty (Diagonalizes (matrix q s F)
    (fun j => (shift (velocity q) (eigen K j-H) s)⁻¹))

theorem Spectrum.trace {K : Body} {H : ℝ} {F : Fibers} (h : Spectrum K H F)
    (hne : ∀ j, eigen K j ≠ H) : pairedTrace F F = resolvent K H := by
  have he (q : Bool) (s : ℝ) : row q s (pairedTrace F F) = row q s (resolvent K H) := by
    rw [row_pair]
    obtain ⟨D⟩ := h q s
    have hh := along_line K hne q s
    refine (trace_of_similarity D.b D.U.toContinuousLinearMap D.U.symm.toContinuousLinearMap
      D.D _ D.entries D.U.symm_apply_apply D.U.apply_symm_apply D.spectral ?_).trans hh.tsum_eq
    simpa only [norm_pow] using hh.summable.norm
  exact Prod.ext (BoundedContinuousFunction.ext fun s => he true s)
    (BoundedContinuousFunction.ext fun s => he false s)

end Polygon.Tail
