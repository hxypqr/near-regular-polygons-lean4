import Polygon.OrbitSquareCoordLinear
import Polygon.OrbitSquareCoordAlgebra

/-! The seven genuine nonlinear coordinates in the indecomposable quotient. -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad.Physical
open Module OrbitMark Filter Topology

variable {ι : Type} [Fintype ι] (A : Invariants 4 ι)

lemma shift_row : HasRow A areaShift 0 (paperEquiv A Square.areaRow) := by
  have h := (hdet A).sub (HasRow.const A 1)
  rw [sub_self,sub_zero] at h
  apply h.congr
  filter_upwards [positive] with x hx
  rw [areaShift,determinant,abs_of_pos hx]

lemma gram_w : HasRow A (fun x => gramU x ^ 2 + gramV x ^ 2)
    0 (paperEquiv A (Pi.single 1 1)) := by
  have hn := ((((hl A).sq.add (hb2 A)).add ((hz2 A).scale (1/4))).mul (hw A)).sub
    (((hl A).scale 2).mul ((hbd A).add (hzuv A)))
  have hd := (hdet A).sq
  simp only [one_pow,one_smul,mul_zero,add_zero,sub_zero,mul_one,zero_smul] at hn hd
  have h := hn.div_one hd
  simp_rw [gramW_eq]
  convert h using 1
  rw [paperEquiv_apply]
  simp
  module

lemma gram_b2 : HasRow A (fun x => gramB x ^ 2) 0 (paperEquiv A (Pi.single 2 1)) := by
  have h := (hl A).sq.mul (hb2 A)
  simp only [one_pow,one_smul,mul_zero,zero_smul,add_zero] at h
  simp_rw [gramB_eq,mul_pow]
  convert h using 1
  rw [paperEquiv_apply]
  simp

lemma hD : ∃ r, HasRow A D 1 r := by
  have h := (((hl A).sq.add (hb2 A)).sub ((hz2 A).scale (1/4)))
  simp only [one_pow,mul_zero,add_zero,sub_zero] at h
  exact ⟨_,h⟩

lemma hE : ∃ r, HasRow A E 0 r := by
  have h := ((hzuv A).sub ((hl A).mul (hw A))).scale 2
  simp only [mul_zero,sub_zero] at h
  exact ⟨_,h⟩

lemma gram_bd : HasRow A (fun x => gramB x * (gramU x ^ 2 - gramV x ^ 2))
    0 (paperEquiv A (Pi.single 3 1)) := by
  obtain ⟨_,hd⟩ := hD A
  obtain ⟨_,he⟩ := hE A
  have hn := (hl A).mul ((hd.mul (hbd A)).add ((hb2 A).mul he))
  have hh := (hdet A).sq
  simp only [one_pow,one_smul,mul_zero,add_zero,zero_smul] at hn hh
  simp_rw [gramBD_eq]
  convert hn.div_one hh using 1
  rw [paperEquiv_apply]
  simp

lemma gram_dd : HasRow A (fun x => (gramU x ^ 2 - gramV x ^ 2)^2)
    0 (paperEquiv A (Pi.single 4 1)) := by
  obtain ⟨_,hd⟩ := hD A
  obtain ⟨_,he⟩ := hE A
  have hn := ((hd.sq.mul (hd2 A)).add (((hd.scale 2).mul (hbd A)).mul he)).add
    ((hb2 A).mul he.sq)
  have hh := (hdet A).sq.sq
  simp only [one_pow,zero_pow (by decide : 2 ≠ 0),one_smul,mul_zero,
    add_zero,zero_smul] at hn hh
  simp_rw [gramDD_eq]
  convert hn.div_one hh using 1
  rw [paperEquiv_apply]
  simp

lemma gram_z2 : HasRow A (fun x => gramZ x ^ 2) 0 (paperEquiv A (Pi.single 5 1)) := by
  have h := (hl A).sq.mul (hz2 A)
  simp only [one_pow,one_smul,mul_zero,zero_smul,add_zero] at h
  simp_rw [gramZ_eq,mul_pow]
  convert h using 1
  rw [paperEquiv_apply]
  simp

lemma gram_zuv : HasRow A (fun x => gramZ x * gramU x * gramV x)
    0 (paperEquiv A (Pi.single 6 1)) := by
  have hn := (hl A).mul (((((hl A).sq.sub (hb2 A)).add ((hz2 A).scale (1/4))).mul
    (hzuv A)).add (((hz2 A).scale (1/2)).mul ((hbd A).sub ((hl A).mul (hw A)))))
  have hh := (hdet A).sq
  simp only [one_pow,one_smul,mul_zero,add_zero,sub_zero,zero_smul] at hn hh
  simp_rw [gramZUV_eq]
  convert hn.div_one hh using 1
  rw [paperEquiv_apply]
  simp

theorem paper_rows (i : Fin 7) : HasRow A (paper i) 0 (paperEquiv A (Pi.single i 1)) := by
  fin_cases i
  · have he : (Pi.single (0:Fin 7) (1:ℝ)) = Square.areaRow := by
      ext i
      fin_cases i <;> simp [Square.areaRow]
    change HasRow A areaShift 0 (paperEquiv A (Pi.single 0 1))
    rw [he]
    exact shift_row A
  · exact gram_w A
  · exact gram_b2 A
  · exact gram_bd A
  · exact gram_dd A
  · exact gram_z2 A
  · exact gram_zuv A

theorem paper_project (i : Fin 7) :
    A.projection.project (Wave.jet 4 (paper i)) = paperEquiv A (Pi.single i 1) :=
  (paper_rows A i).projected

end OrbitFactor.Quad.Physical
end Polygon
