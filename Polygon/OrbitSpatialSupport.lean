import Polygon.OrbitHexWaveSommerfeldPiJoint
import Polygon.OrbitSpatialClear

/-! # Joint space and frequency densities vanish outside the prescribed tubes -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}


namespace Mesh
variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P) {k d : ℕ}

lemma integrand_support {x : space N} {s : ℝ} {w : Y.Word} {z : CycleSpace P.n}
    (he : Y.integrand C D x h s w z ≠ 0) :
    ∀ i, z.1 i ∈ Y.A.supports (w i) := by
  intro i
  apply subset_tsupport
  change (Y.A.m (w i)).f (z.1 i) ≠ 0
  intro h₀
  have hw : Y.A.spatialWeight w z.1 = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ i) h₀
  apply he
  simp only [integrand,Slab.Configuration.density,packet,Layout.configuration]
  by_cases hz : z.1 ∈ univ.pi (fun _ : Fin (P.n+1) => interior (domain hn hR x h s).pts)
  · rw [Set.indicator_of_mem hz,hw,zero_mul,zero_mul]
  rw [Set.indicator_of_notMem hz,zero_mul,zero_mul]

lemma grouped_support {x : space N} {s : ℝ} {c : Y.Classify k d}
    {j : Fin k ⊕ Fin d} {z : CycleSpace P.n} (he : Y.grouped C D x c j h s z ≠ 0) :
    ∃ w ∈ Y.retained, c w = j ∧ ∀ i, z.1 i ∈ Y.A.supports (w i) := by
  by_contra hh
  apply he
  apply Finset.sum_eq_zero
  intro w hw
  obtain ⟨hw,hj⟩ := Finset.mem_filter.mp hw
  by_contra hu
  exact hh ⟨w,hw,hj,Y.integrand_support hu⟩

def ClearMesh (r : ℝ) :=
  ∀ w ∈ Y.retained, ∀ X : Fin (P.n+1) → Plane, (∀ i, X i ∈ Y.A.supports (w i)) →
    Clear N r X

theorem clear_support {r : ℝ} (H : Y.ClearMesh r) (C D : Cutoff) (x : space N)
    (c : Y.Classify k d) (j : Fin k ⊕ Fin d) (h s : ℝ) :
    Function.support (Y.grouped C D x c j h s) ⊆ {z | Clear N r z.1} := by
  intro z hz
  obtain ⟨w,hw,_,he⟩ := Y.grouped_support hz
  exact H w hw z.1 he

end Mesh
end Polygon.Transfer.NormalForm.Sectors
