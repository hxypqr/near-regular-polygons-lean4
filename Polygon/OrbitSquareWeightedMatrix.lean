import Polygon.OrbitSquareWeightRows
import Polygon.OrbitSquareFormsPerturbation
import Polygon.OrbitSquareCoeffMap
import Polygon.OrbitSquareDomainParity

/-! Identification of the matrix on a weighted ray by corrected weak tests. -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Square Square.Domain Physical Tail.Physical
open scoped RealInnerProductSpace

variable {R : Body} {m n : ℕ}
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 120000

def pair (hR : Regular 4 R) (m n : ℕ) : Fin 2 → H R :=
  ![mode hR m n, mode hR n m]

def correct (hR : Regular 4 R) (m n : ℕ) (x : Params) : Fin 2 → H R :=
  ![responseUV hR m n (bendX x) (bendY x), responseUV hR n m (bendX x) (bendY x)]

theorem pair_weak (hR : Regular 4 R) (m n : ℕ) (i : Fin 2) (G : H R) :
    ⟪pair hR m n i,G⟫ = Frequency m n * ⟪embed R (pair hR m n i),embed R G⟫ := by
  fin_cases i
  · exact mode_weak hR m n G
  · rw [← freq_swap m n]
    exact mode_weak hR n m G

theorem correct_weak (hR : Regular 4 R) (hs : Selected m n)
    (x : Params) (i : Fin 2) (G : H R) :
    ⟪correct hR m n x i,G⟫ - Frequency m n *
      ⟪embed R (correct hR m n x i),embed R G⟫ =
    -firstOperator R (bendX x) (bendY x) (Frequency m n) (pair hR m n i) G := by
  rw [firstOperator_apply]
  fin_cases i
  · exact responseUV_weak hR (Or.inl hs) _ _ G
  · rw [← freq_swap m n]
    exact responseUV_weak hR (Or.inr hs) _ _ G

theorem pair_mass (hR : Regular 4 R) (hs : Selected m n) (i j : Fin 2) :
    ⟪embed R (pair hR m n i),embed R (pair hR m n j)⟫ = if i = j then 1 else 0 := by
  obtain ⟨hm,hn,hne⟩ := hs.positive
  fin_cases i <;> fin_cases j
  · exact (mode_orthogonal hR hm hn hm hn).trans (by simp)
  · exact (mode_orthogonal hR hm hn hn hm).trans (by simp [hne])
  · exact (mode_orthogonal hR hn hm hm hn).trans (by simp [hne.symm])
  · exact (mode_orthogonal hR hn hm hn hm).trans (by simp)

theorem pair_orthonormal (hR : Regular 4 R) (hs : Selected m n) :
    Orthonormal ℝ (fun i => embed R (pair hR m n i)) :=
  orthonormal_iff_ite.mpr (pair_mass hR hs)

theorem affine_entries (hR : Regular 4 R) (hs : Selected m n)
    (x : Params) (i j : Fin 2) :
    affine m n x i j = affineForm (dilation x) (stretchAxis x) (shearAxis x)
      (Frequency m n) (pair hR m n i) (pair hR m n j) := by
  obtain ⟨hm,hn,hne⟩ := hs.positive
  fin_cases i <;> fin_cases j <;> simp only [affine,pair,Matrix.cons_val_zero,Matrix.cons_val_one,
    Matrix.of_apply,Fin.mk_zero,Fin.mk_one]
  · rw [affine_diag hR hm hn,dilation]
    ring
  · rw [affine_cross hR hm hn hne]
  · rw [affine_symm,affine_cross hR hm hn hne]
  · rw [affine_diag hR hn hm,dilation]
    unfold stretch
    ring

lemma effective_entries (hR : Regular 4 R) (m n : ℕ) (x : Params) (i j : Fin 2) :
    effectiveMatrix hR m n (bendX x) (bendY x) i j =
      direct (bendX x) (bendY x) (pair hR m n i) (pair hR m n j) +
      firstForm (bendX x) (bendY x) (Frequency m n)
        (pair hR m n j) (correct hR m n x i) := by
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · rw [← freq_swap m n]
    rfl
  · rw [← freq_swap m n]
    rfl

theorem entries (hR : Regular 4 R) (hs : Selected m n) (x : Params) (i j : Fin 2) :
    fullMatrix hR m n x i j =
      (secondOperator R (dilation x) (stretchAxis x) (shearAxis x)
        (bendX x) (bendY x) (Frequency m n) (pair hR m n i) +
        firstOperator R (bendX x) (bendY x) (Frequency m n) (correct hR m n x i))
          (pair hR m n j) := by
  rw [fullMatrix,Matrix.add_apply,affine_entries hR hs,effective_entries,
    add_apply,secondOperator_apply,firstOperator_apply,firstForm_comm,add_assoc]

end Polygon.OrbitFactor.Quad.Weighted
