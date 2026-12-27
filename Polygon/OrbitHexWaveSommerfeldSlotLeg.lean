import Polygon.OrbitHexWaveSommerfeldSlotSplice

/-! Splitting off the two directed legs incident to the chosen
spatial site. All other legs are independent of that site. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}

namespace Mesh
variable (Y : Mesh P) (Z : Slab) (p : space N) (h : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) (i : Fin (S.degree+1))
    (X : Fin S.degree → Plane) (Q : Fin (S.degree+1) → ℝ)

def leg (x y : Plane) (q : ℝ) : ℂ :=
  Temporal.bare (Y.slotApertures Z S i) (Tail.Fan.delta p (Y.A.edge (w i)))
    (centerFrame p (Y.A.edge (w i)) x) (centerFrame p (Y.A.edge (w i)) y)
    h ((S.label i).instant P.t) q

def slotPair (y : Plane) : ℂ :=
  (Y.A.m (w i)).f y * Y.leg Z p h S w i (splice i X 0 (previous i)) y (Q i) *
    Y.leg Z p h S w (i+1) y (splice i X 0 (i+1)) (Q (i+1))

def remnant : ℂ :=
  ∏ j ∈ (Finset.univ.erase i).erase (i+1),
    Y.leg Z p h S w j (splice i X 0 (previous j)) (splice i X 0 j) (Q j)

lemma split_legs (y : Plane) :
    Y.slotBare Z p h S w (splice i X y) Q =
      Y.leg Z p h S w i (splice i X 0 (previous i)) y (Q i) *
      (Y.leg Z p h S w (i+1) y (splice i X 0 (i+1)) (Q (i+1)) *
        Y.remnant Z p h S w i X Q) := by
  have hn := S.enough (by linarith [P.steps])
  have hi := step_distinct hn i
  change (∏ j, Y.leg Z p h S w j (splice i X y (previous j)) (splice i X y j) (Q j)) = _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ (i+1)⟩),
    previous_next,splice_same,splice_other hi,splice_other (previous_distinct hn i)]
  congr 2
  refine Finset.prod_congr rfl fun j hj => ?_
  obtain ⟨hj,hj'⟩ := Finset.mem_erase.mp hj
  have hp : previous j ≠ i := fun he => hj ((previous_step j).symm.trans (by rw [he]))
  rw [splice_other hp,splice_other (Finset.mem_erase.mp hj').1]

def outerMasks (K : Body) : ℂ :=
  {U : Fin S.degree → Plane | ∀ j, j ≠ i → splice i U 0 j ∈ interior K.pts}.indicator
    (fun U => ∏ j ∈ Finset.univ.erase i, (Y.A.m (w j)).f (splice i U 0 j)) X

lemma split_masks (K : Body) (y : Plane) :
    (univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)).indicator
      (Y.A.spatialWeight w) (splice i X y) =
      Y.outerMasks S w i X K * (interior K.pts).indicator (Y.A.m (w i)).f y := by
  by_cases hy : y ∈ interior K.pts
  · rw [indicator_of_mem hy,outerMasks]
    by_cases hx : X ∈ {U : Fin S.degree → Plane | ∀ j, j ≠ i → splice i U 0 j ∈ interior K.pts}
    · have hu : splice i X y ∈ univ.pi (fun _ : Fin (S.degree+1) => interior K.pts) := by
        intro j _
        by_cases hj : j = i
        · rwa [hj,splice_same]
        rw [splice_other hj]
        exact hx _ hj
      rw [indicator_of_mem hu,indicator_of_mem hx,Layout.spatialWeight,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ i),splice_same]
      congr 1
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [splice_other (Finset.mem_erase.mp hj).1]
    have hu : splice i X y ∉ univ.pi (fun _ : Fin (S.degree+1) => interior K.pts) := by
      intro hm
      apply hx
      intro j hj
      rw [← splice_other hj X y]
      exact hm j (mem_univ _)
    rw [indicator_of_notMem hu,indicator_of_notMem hx,zero_mul]
  have hu : splice i X y ∉ univ.pi (fun _ : Fin (S.degree+1) => interior K.pts) :=
    fun hm => hy ((splice_same i X y) ▸ hm i (mem_univ _))
  rw [indicator_of_notMem hu,indicator_of_notMem hy,mul_zero]

end Mesh
end Polygon.Transfer.NormalForm.Sectors

