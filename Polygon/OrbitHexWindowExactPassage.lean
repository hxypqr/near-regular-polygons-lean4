import Polygon.OrbitHexWindowExactException

/-! # Positive orbit mass is equivalent to an actual interior passage

The test is simultaneous in all retained cells and uses their nonzero
loci. No boundary-only contact can contribute to the integrated mass. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan
open scoped Classical
variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {σ : Accuracy P} {U : Y.Anchors} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S} {l : Fin (S.degree+1) → Beam.Image}
    {x : space 6} {k : ℕ}

variable {F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

namespace HexSamples
variable (A : HexSamples P r F) {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (F E)}
    {i : Fin 48}

def Passage (Y : Mesh P) (E : Finset (Fin (P.n+1))) (w : Y.SlotWord (F E)) (i : Fin 48) :=
  ∃ (h : Isolated E) (t : ℝ), t ∈ Ioo 0 (baseLength (trials j)) ∧
    let V := (A.ordered E h).read (HexCurve.sample P (A.route i) t)
    ∀ l, ¬Y.nearTip r (w l) ∧ V l ∈ interior R.pts ∧ (Y.A.m (w l)).f (V l) ≠ 0

lemma mass_nonneg : 0 ≤ A.mass Y E w i :=
  setIntegral_nonneg measurableSet_Icc (fun _ _ => A.weights_nonneg)

theorem mass_pos_iff (hP : P.t < 1) :
    0 < A.mass Y E w i ↔ A.Passage Y E w i := by
  let L := baseLength (trials j)
  let g := A.weights Y E w i
  have hc : Continuous g := A.weights_continuous hP
  have hi : IntegrableOn g (Icc 0 L) := hc.continuousOn.integrableOn_Icc
  have hn' : 0 ≤ g := fun _ => A.weights_nonneg
  constructor
  · intro hp
    by_contra hn
    apply hp.ne'
    apply (integral_eq_zero_iff_of_nonneg hn' hi).mpr
    filter_upwards [(A.physical i).open_samples P] with t ht
    change A.weights Y E w i t = 0
    unfold weights
    split
    next h =>
      by_contra hg
      refine hn ⟨h,t,ht.1,?_⟩
      let V := (A.ordered E h).read (HexCurve.sample P (A.route i) t)
      change ∀ l, ¬Y.nearTip r (w l) ∧ V l ∈ interior R.pts ∧ (Y.A.m (w l)).f (V l) ≠ 0
      intro l
      have hh : Y.outerCell r (w l) (V l) ≠ 0 := fun h₀ =>
        hg (Finset.prod_eq_zero (Finset.mem_univ l) h₀)
      have hf := (Y.outerCell_support hh).1
      exact ⟨hf,ht.2 _,fun h₀ => hh (by simp [Mesh.outerCell,hf,Mesh.cell,h₀])⟩
    exact rfl
  rintro ⟨h,t,ht,hv⟩
  have hg : g t ≠ 0 := by
    simp only [g,weights,dif_pos h]
    apply Finset.prod_ne_zero_iff.mpr
    intro l _
    obtain ⟨hf,_,he⟩ := hv l
    rw [Mesh.outerCell,if_neg hf]
    intro hz
    exact he (by rw [(Y.cell_value _ _).2,hz,Complex.ofReal_zero])
  apply (integral_pos_iff_support_of_nonneg hn' hi).mpr
  rw [Measure.restrict_apply' measurableSet_Icc]
  apply Measure.measure_pos_of_mem_nhds volume (x:=t)
  exact inter_mem (hc.isOpen_support.mem_nhds hg)
    (mem_of_superset (isOpen_Ioo.mem_nhds ht) Ioo_subset_Icc_self)

lemma mass_zero_of_no_passage (hP : P.t < 1) (h : ¬A.Passage Y E w i) :
    A.mass Y E w i = 0 :=
  le_antisymm (le_of_not_gt (mt (A.mass_pos_iff hP).mp h)) A.mass_nonneg

end HexSamples
end Polygon.Transfer.NormalForm.Sectors

