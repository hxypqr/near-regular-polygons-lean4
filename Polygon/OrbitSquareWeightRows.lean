import Polygon.OrbitSquareWeightProject
import Polygon.OrbitSquareWeightProfile
import Polygon.OrbitSquareRows
import Polygon.OrbitSquareEffectiveMatrix

/-! # Recovering the square rank from directional splitting limits

The two diagonal-axis affine modes and the dilation are scaled by t².
Only the two alternating vertex motions are scaled by t. The criterion
allows either labeling of the eigenvalues at crossings. -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Square Square.Domain Physical Transfer Low CornerRate

variable {R : Body} {m n : ℕ} {hR : Regular 4 R} {ι : Type} [Fintype ι]
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def affine (m n : ℕ) (x : Params) : MatrixSplit.Mat :=
  let z := -2 * c * x 0 * Frequency m n
  let b := stretchAxis x * stretch m n
  let a := if (m+n)%2 = 1 then shearAxis x * Square.off m n else 0
  !![z+b,a;a,z-b]

def fullMatrix (hR : Regular 4 R) (m n : ℕ) (x : Params) : MatrixSplit.Mat :=
  affine m n x + effectiveMatrix hR m n (bendX x) (bendY x)

def Limits (hR : Regular 4 R) : Prop :=
  ∀ {m n : ℕ} (hs : Selected m n), Test (splitting (by decide) hR (start hR hs))
    (fun x => MatrixSplit.value (fullMatrix hR m n x))

lemma matrix_symm (hR : Regular 4 R) (m n : ℕ) (x : Params) :
    (fullMatrix hR m n x).IsSymm := by
  have h : (affine m n x).IsSymm := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  exact h.add (effectiveMatrix_symm ..)

lemma matrix_value (hR : Regular 4 R) (m n : ℕ) (x : Params) :
    MatrixSplit.value (fullMatrix hR m n x) =
      (stretchAxis x * stretch m n +
        MatrixSplit.h (effectiveMatrix hR m n (bendX x) (bendY x)))^2 +
      ((if (m+n)%2 = 1 then shearAxis x * Square.off m n else 0) +
        MatrixSplit.a (effectiveMatrix hR m n (bendX x) (bendY x)))^2 := by
  simp [MatrixSplit.value,MatrixSplit.h,MatrixSplit.a,fullMatrix,affine]
  ring

lemma Limits.even_row (h : Limits hR) (hs : Selected m n) (he : Even (m+n))
    (A : Invariants 4 ι) :
    FromSplitting hR A (evenRow (splittingL m n / stretch m n)) := by
  obtain ⟨hm,hn,_⟩ := hs.positive
  have hmn : m < n := by unfold Selected at hs; omega
  let B := stretch m n
  let L := splittingL m n
  have hz : (m+n)%2 ≠ 1 := by rw [Nat.even_iff.mp he]; decide
  have hp := splitting_project A (start_doublet hR hs) (h hs)
    (s:=transition (diagVec B L)) (by simp +decide [transition,diagVec,unit])
    (by
      refine ⟨16*(L^2+(evenCoupling hR m n)^2),fun x _ => ?_⟩
      rw [← even_profile, matrix_value, if_neg hz, effectiveMatrix_half hR hm hn,
        effectiveMatrix_even hR hm hn he]
      unfold evenProfile diagProfile B L
      ring)
  refine ⟨start hR hs,(B^2)⁻¹,start_doublet hR hs,?_⟩
  rw [even_normalize (stretch_ne hmn),map_smul,hp]
  rfl

lemma Limits.odd_row (h : Limits hR) (hs : Selected m n) (ho : Odd (m+n))
    (A : Invariants 4 ι) :
    ∃ w, FromSplitting hR A (oddRow (Kmixed m n / Square.off m n) w) := by
  obtain ⟨hm,hn,_⟩ := hs.positive
  have hmn : m < n := by unfold Selected at hs; omega
  let B := stretch m n
  let L := splittingL m n
  let D := Square.off m n
  let T := Kmixed m n
  have hp := splitting_project A (start_doublet hR hs) (h hs)
    (s:=transition (diagVec B L + crossVec D T))
    (by simp +decide [transition,diagVec,crossVec,unit])
    (by
      refine ⟨16*L^2,fun x _ => ?_⟩
      rw [← odd_profile, matrix_value, if_pos (Nat.odd_iff.mp ho), effectiveMatrix_half hR hm hn,
        effectiveMatrix_odd hR hm hn ho]
      unfold oddProfile diagProfile crossProfile B L D T
      ring)
  obtain ⟨q,hq⟩ := odd_normalize (off_ne hm hmn) T B L
  refine ⟨q,start hR hs,(D^2)⁻¹,start_doublet hR hs,?_⟩
  rw [show oddRow (Kmixed m n / Square.off m n) q = _ from hq,map_smul,hp]
  rfl

theorem Limits.rows (h : Limits hR) (hn : 3 ≤ 4) (A : Invariants 4 ι) :
    SquareRows realLaw hn hR A (11/20) (Tail.arcBound hn hR) := by
  obtain ⟨S,l,p,hS,hs,ha,hp⟩ := geometry hn hR A
  have h13 := h.even_row (m:=1) (n:=3) (by unfold Selected; omega) ⟨2,rfl⟩ A
  have h24 := h.even_row (m:=2) (n:=4) (by unfold Selected; omega) ⟨3,rfl⟩ A
  have h15 := h.even_row (m:=1) (n:=5) (by unfold Selected; omega) ⟨3,rfl⟩ A
  obtain ⟨w,h12⟩ := h.odd_row (m:=1) (n:=2) (by unfold Selected; omega)
    ⟨1,rfl⟩ A
  obtain ⟨w',h14⟩ := h.odd_row (m:=1) (n:=4) (by unfold Selected; omega)
    ⟨2,rfl⟩ A
  refine ⟨S,paperEquiv A,l,p,w,w',1,1,hS,hs,by rw [one_smul,ha],by rw [one_smul,hp],?_⟩
  intro r hr
  simp only [splitRows, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl
  · exact h13
  · exact h24
  · exact h15
  · exact h12
  · exact h14

end Polygon.OrbitFactor.Quad.Weighted
