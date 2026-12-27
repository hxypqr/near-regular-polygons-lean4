import Polygon.OrbitRouteFollow
import Polygon.OrbitHexWaveSommerfeldStrictSupport
import Polygon.OrbitSpatialRepresentative

/-! # Time and radial collars of an unmarked passage -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped Fin.CommRing
variable {N r : ℕ} [NeZero N] [NeZero r] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {A : Finset (Fin (S.degree+1))}

namespace CutOrder
variable {n : ℕ} [NeZero n] {s : Finset (Fin n)} (hs : s.card = r) (T : Fin n → ℝ)

def passage (i : Fin r) : ℝ :=
  ∑ j ∈ Finset.range (between hs i), T (atSlot hs i + (Nat.cast j : Fin n) + 1)

lemma passage_charge (i : Fin r) :
    passage hs T i + T (atSlot hs (i+1)) = charge hs T i := by
  rw [charge,Finset.sum_range_succ,arrival,passage]

theorem passage_range (ht : ∀ i, 0 < T i) (ha : ∀ i ∈ s, i+1 ∉ s) (i : Fin r) :
    passage hs T i ∈ Ioo 0 (∑ j, T j) := by
  have hp (j : Fin r) : 0 < passage hs T j :=
    Finset.sum_pos (fun _ _ => ht _) ⟨0,Finset.mem_range.mpr (between_pos hs ha j)⟩
  have hl (j : Fin r) : passage hs T j < charge hs T j := by
    rw [←passage_charge];exact lt_add_of_pos_right _ (ht _)
  rw [← partition hs T]
  exact ⟨hp _,(hl i).trans_le (Finset.single_le_sum (f:=charge hs T)
    (fun j _ => ((hp j).trans (hl j)).le) (Finset.mem_univ i))⟩

theorem passage_time (ha : A.card = r) (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin r) :
    passage ha (elapsed P S) i ∈ Ioo 0 L := by
  simpa only [elapsed_sum] using passage_range ha _ (elapsed_pos S) hs i

end CutOrder
open CutOrder

namespace Mesh
def Collar (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (z : space N) (i : Fin (S.degree+1)) (ρ : ℝ) :=
  ∀ u ∈ Y.A.supports (w (previous i)) ∪ Y.A.supports (w i),
    ρ ≤ dist u (point (Y.A.edge (w i)+1) z)

theorem marked_collars {b : ℝ} (hw : w ∈ Y.surviving b Z S) (ha : A.card = r)
    (hs : ∀ j ∈ A, Y.Shielded Z S w j) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ᶠ z in 𝓝 (0:space N),
      ∀ i, Y.Collar S w z (atSlot ha i) ρ := by
  obtain ⟨X,hX⟩ := Y.realizes hw
  choose a h₀ hh using fun i => (hs _ (marked ha i)).radii
  obtain ⟨j,_,hj⟩ := Finset.exists_min_image Finset.univ a Finset.univ_nonempty
  refine ⟨a j,h₀ j,?_⟩
  filter_upwards [eventually_all.mpr hh] with z hz i u hu
  refine (hj i (Finset.mem_univ _)).trans ?_
  rw [← point_lens]
  rcases hu with h|h
  · exact (hz i u h _ (hX _) true).1
  · exact (hz i _ (hX _) u h true).2

end Mesh
end Polygon.Transfer.NormalForm.Sectors
