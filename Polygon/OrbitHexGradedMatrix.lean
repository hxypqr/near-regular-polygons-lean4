import Polygon.OrbitHexGradedSigned
import Polygon.OrbitHexGradedCoverage
import Polygon.OrbitHexPhysicalFinite

/-! A finite arithmetic criterion for the actual invariant presentation.
The 38 columns, their coverage and the full row reconstruction are
proved here. The only scalar checks are specialization of the displayed
numbers in the fixed graph ring. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark OrbitFactor Module Finset Concrete

variable {ι : Type} [Fintype ι] (A : Invariants 6 ι)

def component (i : Fin 6) (k : Fin (width i)) (c : Var → ℂ) : ℝ :=
  ∑ u : Fin (i.val+1) → Var, (coefficient c u).re * sign i (List.ofFn u) k

theorem evaluate (ξ : Dual ℝ V) (i : Fin 6) {c : Var → ℂ}
    (hc : ∀ x : V, (ξ x : ℂ) = ∑ j, c j * Y j x) :
    A.presentationMap.project (Wave.power (i.val+1) ξ) =
      ∑ k, component i k c • col A i k := by
  rw [projected_power A ξ _ hc]
  have he (u : Fin (i.val+1) → Var) :
      (coefficient c u).re • row A (List.ofFn u) =
        ∑ k, ((coefficient c u).re * (sign i (List.ofFn u) k : ℝ)) • col A i k := by
    rw [signed_expansion A i _ List.length_ofFn,Finset.smul_sum]
    exact sum_congr rfl fun k _ => smul_smul _ _ _
  simp only [he]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [component,Finset.sum_smul]

abbrev Coeffs := Fin 12 → Bool → Var → ℂ

def Represents (c : Coeffs) : Prop := ∀ j o x,
  (Physical.value (trials j) o x : ℂ) = ∑ k, c j o k * Y k x

def entry (c : Coeffs) (i : Fin 6) (j k : Fin (width i)) : ℝ :=
  w₁ (trials (sample i j)) * component i k (c (sample i j) true) +
  w₂ (trials (sample i j)) * component i k (c (sample i j) false)

lemma reconstruct {c : Coeffs} (hc : Represents c) (i : Fin 6) (j : Fin (width i)) :
    Physical.weighted A (trials (sample i j)) (i.val+1) =
    ∑ k, entry c i j k • col A i k := by
  have hr (o : Bool) (x : V) : (Physical.row (trials (sample i j)) o x : ℂ) =
      ∑ k, c (sample i j) o k * Y k x := by
    rw [Physical.row_value (Physical.trials_pos _)]
    exact hc _ _ _
  rw [Physical.weighted,evaluate A _ i (hr true),evaluate A _ i (hr false),
    Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [entry,add_smul,smul_smul,smul_smul]

def Specializes (c : Coeffs) : Prop := ∀ i j k, Compatible i j k (entry c i j k)

theorem arithmetic {c : Coeffs} (hc : Represents c) (hm : Specializes c) :
    Physical.Arithmetic A := by
  obtain ⟨d,hd,_,hcover⟩ := grading A
  let M (i : Fin 6) := Matrix.of fun j k => (entry c i j k : ℂ)
  refine ⟨M,d,col A,fun _ _ => 0,hm,hd,?_,?_,?_⟩
  · intro i j hj
    exact Submodule.span_mono Set.subset_union_left (hcover i j hj)
  · intro i j
    simp only [M,Matrix.of_apply,Complex.ofReal_re,smul_zero,sub_zero]
    exact (reconstruct A hc i j).symm
  · intro i j; simp [M]

def amplitudes : Coeffs := fun j o => (expansion (Physical.row (trials j) o)).choose

theorem represented : Represents amplitudes := by
  intro j o x
  rw [← Physical.row_value (Physical.trials_pos j)]
  exact (expansion (Physical.row (trials j) o)).choose_spec x

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

theorem data (hb : Physical.Bounds hn hR) (hm : Specializes amplitudes) :
    EntryData hn hR A := Physical.data hb (arithmetic A represented hm)

theorem data_actual (hb : Physical.Bounds hn hR) (hm : Specializes amplitudes) :
    EntryData hn hR (Dihedral.invariants hn) := data _ hb hm

end Polygon.Hexagon.Graded

