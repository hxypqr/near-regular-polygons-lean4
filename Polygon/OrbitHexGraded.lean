import Polygon.OrbitHexGradedArms
import Polygon.OrbitHexGradedFastCheck
import Polygon.OrbitHexGradedReduction

/-! All arithmetic, homogeneous-coordinate and coverage conditions for
the marked hexagonal matrix. The only remaining circuit hypotheses are
the analytic trace bounds at the selected frequencies. -/
noncomputable section
namespace Polygon.Hexagon.Graded.Fast
open Physical Concrete OrbitMark Real

lemma tracks_real (w : Z) (hw : w ≠ 1) :
    Tracks (Graded.wave w 1 hw (by simp)) (disp w false) := by
  intro i
  let a := (1-w)*idx i
  let j := posIdx a
  have he : OrbitMark.read i (Graded.wave w 1 hw (by simp)) = Polygon.vertex 6 j := by
    apply plus_inj
    change plus (Graded.raw w 1 i) = _
    rw [raw_apply,mul_one,vertex_phase]
    have h : idx j = a := (ZMod.finEquiv 6).apply_symm_apply _
    rw [h]
  rw [he]
  exact Fast.vertex j

lemma tracks_imag (w : Z) (hw : w ≠ 1) (hz : w ≠ 0) :
    Tracks (Graded.wave w Complex.I hw (fun h => False.elim (hz h))) (disp w true) := by
  intro i
  let a := (1-w)*idx i
  let j := posIdx a
  have he : OrbitMark.read i (Graded.wave w Complex.I hw (fun h => False.elim (hz h))) =
      J (Polygon.vertex 6 j) := by
    apply plus_inj
    change plus (Graded.raw w Complex.I i) = _
    have hj (p : Plane) : plus (J p) = plus p * Complex.I := by
      apply Complex.ext <;> simp [plus,J,Selection.turn]
    rw [raw_apply,hj,vertex_phase,show idx j = a from (ZMod.finEquiv 6).apply_symm_apply _]
  rw [he]
  change Lifts (J (Polygon.vertex 6 j)) (-(q j).2,(q j).1)
  exact ⟨(Fast.vertex j).2.neg,(Fast.vertex j).1⟩

lemma residue_graph (j : Fin 12) (o : Bool) (k : Var) :
    Graph (numbers j o k) (Graded.residue j o k) := by
  have he : Fast.read j o (freq k) (positive k) = Graded.residue j o k := verified j o k
  rw [← he,numbers,readCoeff,Fast.read]
  by_cases hk : k = 0
  · rw [dif_pos hk,if_pos ((freq_zero k).mpr hk)]
    exact (tracks_real 0 (by decide)).eval j o
  · have hz : freq k ≠ 0 := fun h => hk ((freq_zero k).mp h)
    rw [dif_neg hk,if_neg hz,div_eq_mul_inv]
    have hi : Graph (if positive k then -Complex.I else Complex.I)
        (if positive k then -3303 else 3303) := by
      have h : Graph Complex.I 3303 := Concrete.enter Concrete.i_pair
      split
      · exact h.neg
      · exact h
    have h0 : Graph (↑(Physical.value (trials j) o (Graded.axis k 1 hk)) : ℂ)
        (Fast.eval (disp (freq k) false) j o) := (tracks_real _ (freq_ne k)).eval j o
    have h1 : Graph (↑(Physical.value (trials j) o (Graded.axis k Complex.I hk)) : ℂ)
        (Fast.eval (disp (freq k) true) j o) := (tracks_imag _ (freq_ne k) hz).eval j o
    exact (h0.add (hi.mul h1)).mul Graph.half

end Polygon.Hexagon.Graded.Fast

namespace Polygon.Hexagon.Graded
open OrbitFactor OrbitMark Concrete Transfer Wave

theorem residues : Residues := Fast.residue_graph

theorem specializes : Specializes numbers := numerical residues

variable {ι : Type} [Fintype ι] {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

theorem data_final (A : Invariants 6 ι) (hb : Physical.Bounds hn hR) :
    EntryData hn hR A := from_residues hb residues

theorem actual (hb : Physical.Bounds hn hR) :
    EntryData hn hR (Dihedral.invariants hn) := data_final _ hb

theorem generation (A : Invariants 6 ι) (hb : Physical.Bounds hn hR)
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space 6 →L[ℝ] W}
    (Z : Tail.Contours hn hR J) (S : MarkedSeries hn hR) :
    Generation (S.fullRow A) 6 := (data_final A hb).generation rfl Z S

end Polygon.Hexagon.Graded
