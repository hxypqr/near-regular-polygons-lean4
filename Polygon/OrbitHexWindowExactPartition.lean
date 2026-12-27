import Polygon.OrbitHexWindowExactGate

/-! # Unsigned coverage by the actual spatial labels, before removing images

Products are taken only over unerased sites. In particular there is no
spurious factor counting choices of a label at an erased site. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

namespace Mesh
variable (Y : Mesh P)
variable {I : Type} [Fintype I]

def baseWeight (r : ℝ) (X : I → Plane) (w : I → Fin Y.A.count) :=
  ∏ i, Y.outerCell r (w i) (X i)

lemma baseWeight_range (r : ℝ) (X : I → Plane) (w : I → Fin Y.A.count) :
    Y.baseWeight r X w ∈ Icc (0:ℝ) 1 := by
  have h (i) : Y.outerCell r (w i) (X i) ∈ Icc (0:ℝ) 1 := by
    unfold outerCell
    split
    · exact ⟨le_rfl,zero_le_one⟩
    exact (Y.cell_value _ _).1
  exact ⟨Finset.prod_nonneg fun i _ => (h i).1,
    Finset.prod_le_one (fun i _ => (h i).1) fun i _ => (h i).2⟩

lemma baseWeight_smooth (r : ℝ) (w : I → Fin Y.A.count) :
    ContDiff ℝ ∞ (fun X => Y.baseWeight r X w) := by
  have hh (s : Finset I) : ContDiff ℝ ∞ fun X : I → Plane =>
      ∏ i ∈ s, Y.outerCell r (w i) (X i) := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact contDiff_const
    | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact ((Y.outerCell_smooth r (w i)).comp (contDiff_apply ℝ Plane i)).mul ih
  exact hh _

lemma baseWeight_support (hε : 4 * Y.ε ≤ r) {X : I → Plane} {w : I → Fin Y.A.count}
    (he : Y.baseWeight r X w ≠ 0) (i : I) :
    ¬Y.nearTip r (w i) ∧ X i ∈ Y.A.supports (w i) ∧ InteriorCut 6 (r/2) (X i) := by
  have hi : Y.outerCell r (w i) (X i) ≠ 0 := fun h =>
    he (Finset.prod_eq_zero (Finset.mem_univ i) h)
  obtain ⟨hn',hx⟩ := Y.outerCell_support hi
  exact ⟨hn',hx,Y.far_support hε hn' hx⟩

lemma baseWeight_factor (r : ℝ) (X : Fin (S.degree+1) → Plane) (w : Y.SlotWord S) :
    (Y.baseWeight r X w : ℂ) =
      Y.slotWeight r (S:=S) w * ∏ i, (Y.A.m (w i)).f (X i) := by
  rw [baseWeight,Complex.ofReal_prod,slotWeight,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : Y.nearTip r (w i)
  · simp [outerCell,h,farMask]
  simp [outerCell,h,farMask,(Y.cell_value (w i) (X i)).2]

abbrev Kept {n : ℕ} (E : Finset (Fin (n+1))) := ↥(Finset.univ \ E)
abbrev KeptWord (E : Finset (Fin (P.n+1))) := Kept E → Fin Y.A.count

def labelMass (r : ℝ) (E : Finset (Fin (P.n+1))) (X : Fin (P.n+1) → Plane) :=
  ∑ w : Y.KeptWord E, Y.baseWeight r (fun i : Kept E => X i.val) w

lemma labelMass_eq {b : CornerCutoff 6 r}
    (hb : ∀ x ∈ R.pts, b.far x = ∑ j, Y.outerCell r j x)
    (E : Finset (Fin (P.n+1))) {X : Fin (P.n+1) → Plane} (hx : ∀ i, X i ∈ R.pts) :
    Y.labelMass r E X = b.exterior E X := by
  let g := fun i : Kept E => fun j => Y.outerCell r j (X i.val)
  have hs := Fintype.prod_sum (κ := fun _ : Kept E => Fin Y.A.count) g
  unfold labelMass baseWeight
  rw [←hs,CornerCutoff.exterior,Finset.prod_subtype (p := fun i => i ∈ Finset.univ \ E) _ (fun i => Iff.rfl)]
  exact Finset.prod_congr rfl fun (i : Kept E) _ => (hb _ (hx i.val)).symm

theorem masks_cover (hε : 4 * Y.ε ≤ r) :
    ∃ b : CornerCutoff 6 r, (∀ x ∈ R.pts, Y.exteriorField r x = ↑(b.far x)) ∧
      ∀ E : Finset (Fin (P.n+1)), ∀ X : Fin (P.n+1) → Plane, (∀ i, X i ∈ R.pts) →
        Y.labelMass r E X = b.exterior E X := by
  obtain ⟨b,hb⟩ := Y.cutoff_of_masks hε
  exact ⟨b,fun x hx => (Y.outerCell_field r x).trans (congrArg Complex.ofReal (hb x hx).symm),
    fun E _ hx => Y.labelMass_eq hb E hx⟩

theorem labelMass_signed (hε : 4 * Y.ε ≤ r) {X : Fin (P.n+1) → Plane}
    (hx : ∀ i, X i ∈ R.pts) (hc : Clear 6 r X) :
    ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset,
      (-1:ℝ)^(S \ E).card * Y.labelMass r E X = 1 := by
  obtain ⟨b,_,hb⟩ := Y.masks_cover hε
  refine Eq.trans ?_ (b.isolated_partition hc)
  exact Finset.sum_congr rfl fun S _ => by
    rw [b.expand_weight]
    simp_rw [fun E => hb E X hx]

end Mesh
end Polygon.Transfer.NormalForm.Sectors

