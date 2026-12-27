import Polygon.OrbitHexWindowExactBlocks

/-! # Every basepoint admits a synchronized word of positive mass

Erase exactly the samples within the prescribed vertex radius. This is
an isolated erasure and the unsigned sum on that schedule is exactly one.
Continuity connects even endpoint witnesses to interior passages. -/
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
    {i : Fin 48} {t : ℝ}

lemma mass_pos_of_weight (hP : P.t < 1) (ht : t ∈ Icc 0 (baseLength (trials j)))
    (hw : A.weights Y E w i t ≠ 0) : 0 < A.mass Y E w i := by
  let L := baseLength (trials j)
  let g := A.weights Y E w i
  have hc : Continuous g := A.weights_continuous hP
  have hi : IntegrableOn g (Icc 0 L) := hc.continuousOn.integrableOn_Icc
  have hn' : 0 ≤ g := fun _ => A.weights_nonneg
  have hm : t ∈ closure (Ioo 0 L) := by
    rw [closure_Ioo (show (0:ℝ) ≠ L from (A.physical i).chain.pos.ne)]
    exact ht
  obtain ⟨s,hs,h₀⟩ := mem_closure_iff.mp hm (Function.support g) hc.isOpen_support hw
  apply (integral_pos_iff_support_of_nonneg hn' hi).mpr
  rw [Measure.restrict_apply' measurableSet_Icc]
  exact Measure.measure_pos_of_mem_nhds volume (x:=s)
    (inter_mem (hc.isOpen_support.mem_nhds hs)
      (mem_of_superset (isOpen_Ioo.mem_nhds h₀) Ioo_subset_Icc_self))

theorem witness (hP : P.t < 1) (hε : 4 * Y.ε ≤ r)
    (i : Fin 48) (t : ℝ) (ht : t ∈ Icc 0 (baseLength (trials j))) :
    ∃ E, Isolated E ∧ (∑ w, A.weights Y E w i t) = 1 ∧
      ∃ w, 0 < A.weights Y E w i t ∧ 0 < A.mass Y E w i ∧ A.Passage Y E w i := by
  let X := HexCurve.sample P (A.route i) t
  let E := Finset.univ.filter fun k => ¬InteriorCut 6 r (X k)
  have he : Isolated E := by
    intro k hk hp
    exact (A.clear i t ht k).elim (Finset.mem_filter.mp hp).2 (Finset.mem_filter.mp hk).2
  obtain ⟨b,_,hb⟩ := A.coverage hP hε
  have hs : ∑ w, A.weights Y E w i t = 1 := by
    rw [hb i E he t ht]
    apply Finset.prod_eq_one
    intro k hk
    exact b.plateau _ (Classical.byContradiction fun h =>
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ k,h⟩))
  refine ⟨E,he,hs,?_⟩
  have hn' : ∃ w, A.weights Y E w i t ≠ 0 := by
    by_contra! h
    simp [h] at hs
  obtain ⟨w,hw⟩ := hn'
  have hm := A.mass_pos_of_weight hP ht hw
  exact ⟨w,lt_of_le_of_ne A.weights_nonneg hw.symm,hm,(A.mass_pos_iff hP).mp hm⟩

end HexSamples
end Polygon.Transfer.NormalForm.Sectors

