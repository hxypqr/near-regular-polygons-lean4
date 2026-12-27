import Polygon.OrbitHexWaveSommerfeldImage
import Polygon.OrbitHexWaveSommerfeldSlotControl

/-! Selecting a different integration site for each choice of direct
images. The two incident pulses remain entirely arbitrary. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}

variable (Y : Mesh P) (C D : Cutoff) (K : Body) (h : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (i : Fin (S.degree+1))
    (G : Pulse S) (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ)

def imagePair (y : Plane) : ℂ :=
  (Y.A.m (w i)).f y * G i (splice i X 0 (previous i)) y (Q i) *
    G (i+1) y (splice i X 0 (i+1)) (Q (i+1))

def residue : ℂ :=
  ∏ j ∈ (Finset.univ.erase i).erase (i+1),
    G j (splice i X 0 (previous j)) (splice i X 0 j) (Q j)

lemma split_pulses (y : Plane) :
    (∏ j, G j (splice i X y (previous j)) (splice i X y j) (Q j)) =
      G i (splice i X 0 (previous i)) y (Q i) *
      (G (i+1) y (splice i X 0 (i+1)) (Q (i+1)) *
        residue S i G X Q) := by
  have hn := S.enough (by linarith [P.steps])
  have hi := step_distinct hn i
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ (i+1)⟩),
    previous_next,splice_same,splice_other hi,splice_other (previous_distinct hn i)]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  obtain ⟨hj,hj'⟩ := Finset.mem_erase.mp hj
  have hp : previous j ≠ i := fun he => hj ((previous_step j).symm.trans (by rw [he]))
  rw [splice_other hp,splice_other (Finset.mem_erase.mp hj').1]

def imageOuter : ℂ :=
  Y.outerMasks S w i X K * slotFrequency S C D Q * ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) *
    residue S i G X Q

lemma image_split (y : Plane) :
    Y.imageField C D K h S w G (splice i X y,Q) =
      Y.imageOuter C D K h S w i G X Q *
      (interior K.pts).indicator (Y.imagePair S w i G X Q) y := by
  simp only [imageField]
  rw [split_masks,split_pulses S i G X Q y,imageOuter]
  by_cases hy : y ∈ interior K.pts
  · rw [indicator_of_mem hy,indicator_of_mem hy,imagePair]
    ring
  rw [indicator_of_notMem hy,indicator_of_notMem hy]
  simp

theorem image_slice (hi : Integrable (Y.imageField C D K h S w G)) :
    Y.imageIntegral C D K h S w G =
      ∫ Q : Fin (S.degree+1) → ℝ, ∫ X : Fin S.degree → Plane,
        Y.imageOuter C D K h S w i G X Q * ∫ y in interior K.pts, Y.imagePair S w i G X Q y := by
  rw [imageIntegral,integral_splice i hi]
  simp_rw [image_split,integral_const_mul,integral_indicator isOpen_interior.measurableSet]

end Polygon.Transfer.NormalForm.Sectors.Mesh

