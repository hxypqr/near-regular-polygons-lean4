import Polygon.OrbitUnfoldChange
import Polygon.OrbitDensityFree

/-! # Exact invariance of the exponential and every order of its symbol -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open CornerPlan Mesh
open scoped Fin.CommRing
variable {U : Finset (Fin (S.degree+1))} (A : Change Y S w X J m U)
namespace Change
def label (l : Fin (S.degree+1) → Beam.Image) (j : Fin (S.degree+1)) := A.perm j (l j)

lemma sum (f : (Fin (S.degree+1) → Beam.Image) → ℂ) :
    ∑ l ∈ Y.mixedLabels S w X J, f (A.label l) =
      ∑ l ∈ Y.mixedLabels S w X J, f l := by
  let B := Y.mixedLabels S w X J
  have h : Function.Injective A.label := fun a b hab =>
    funext fun j => (A.perm j).injective (congrFun hab j)
  have he : B.image A.label = B := by
    apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injective B h).ge
    intro u hu
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hu
    exact Fintype.mem_piFinset.mpr fun j => A.member j _ (Fintype.mem_piFinset.mp hv j)
  exact (Finset.sum_image h.injOn).symm.trans (congrArg (fun B => ∑ l ∈ B, f l) he)

variable (hl : l ∈ Y.mixedLabels S w X J)
include hl in
lemma direct (j) (hj : j ∈ J) :
    l j ∈ (leg Y S w X j).images := by
  have h := Fintype.mem_piFinset.mp hl j
  rw [Beam.labels,if_pos hj] at h
  exact h

include A in
lemma unit (j) (hj : j ∉ J) :
    token U (previous j) * token U j = 1 := by
  have he := A.member j ⟨false,0⟩ (by simp [Beam.labels,hj])
  simp only [Beam.labels,if_neg hj,Finset.mem_singleton] at he
  have hs := A.sign j ⟨false,0⟩
  rw [he] at hs
  simpa [Beam.sign] using hs.symm

include hl in
lemma phase (z : space n) (v : CycleSpace S.degree) :
    Y.slotPhase S w X J (A.label l) z (Seam.reflect z m U v) =
    Y.slotPhase S w X J l z v := by
  unfold slotPhase Beam.action
  apply Finset.sum_congr rfl
  intro j _
  apply congrArg (fun u => v.2 j * (u - elapsed P S j))
  unfold Beam.pathLength
  by_cases hj : j ∈ J
  · rw [if_pos hj,if_pos hj]
    exact A.trail_eq j hj _ (direct hl j hj) z _ _
  rw [if_neg hj,if_neg hj]
  apply congrArg₂ (cornerTime z _)
  · exact (A.unchanged j hj z _).1
  exact (A.unchanged j hj z _).2

include hl in
lemma product (V : Y.SeriesBundle Z S w J) (k : ℕ) (z : space n) (h : ℝ)
    (v : CycleSpace S.degree) :
    Y.extendedProduct Z S w J V (A.label l) k z h (Seam.reflect z m U v) =
      Y.extendedProduct Z S w J V l k z h v := by
  unfold extendedProduct
  conv_rhs => rw [← one_mul (∏ j, _),← squared U,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  change Y.extendedFactor Z S w J V (A.label l) k z h j
    (Seam.move z m U (previous j) (v.1 (previous j))) (Seam.move z m U j (v.1 j)) (v.2 j) = _
  by_cases hj : j ∈ J
  · simp only [extendedFactor,dif_pos hj,label,A.trail_eq j hj _ (direct hl j hj),A.sign,
      mul_assoc]
  simp only [A.unit j hj,one_mul,extendedFactor,dif_neg hj,
    (A.unchanged j hj z _).1,(A.unchanged j hj z _).2]

end Change

end Polygon.Transfer.NormalForm.Sectors.Unfold
