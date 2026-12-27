import Polygon.OrbitSpatialVisits

/-! # All label sequences may be summed when adjacent tip visits are forbidden -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)

variable (b : HilbertBasis ι ℂ Ambient)

theorem live (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w, Y.value b C D x h s w ≠ 0 →
      w ∈ paths Y.A.m P.t P.n := by
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨_,_,hb⟩ := smooth_fourth Y.W hd hσ
  obtain ⟨δ,hδ,hreach⟩ := Y.confined.reaches
  filter_upwards [Cone.along_arc x Y.fine.valid,Cone.along_arc x (normal_data hn hR),
    hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h hv ho hs hh hu s hs' w hw
  change 0 < h at hh
  have hA := (hv s hs').family (ho s hs') Y.confined hh
  exact hA.slab_live hreach hδ hc hd P.steps (hb _ (hs s hs') h P.t hh hu.le) b hw

open scoped Classical in
def spacedWords (r : ℝ) := Finset.univ.filter (Y.Spaced r)

theorem spaced_rate (H : Y.ClearMesh r) (hc : Away C) (hd : Away D)
    (x : space N) (q : ℝ) :
    Rate q (fun h s => (∑ w ∈ paths Y.A.m P.t P.n, Y.value b C D x h s w) -
      ∑ w ∈ Y.spacedWords r, Y.value b C D x h s w) := by
  classical
  let B := Finset.univ.filter fun w => ¬ Y.Spaced r w
  let T := B.filter Y.miss
  obtain ⟨M,hM⟩ := Rate.sum T (fun w h s => Y.value b C D x h s w)
    (fun w hw => Y.miss_rate b hc hd x q w (Finset.mem_filter.mp hw).2)
  refine ⟨M,?_⟩
  filter_upwards [hM,Y.live b hc hd x,Y.unspaced_zero H b hc hd x] with h hm hl hu s hs
  have ha : ∑ w ∈ paths Y.A.m P.t P.n, Y.value b C D x h s w =
      ∑ w, Y.value b C D x h s w :=
    Finset.sum_subset (Finset.subset_univ _) fun w _ hw =>
      not_ne_iff.mp fun hne => hw (hl s hs w hne)
  have hb : ∑ w ∈ T, Y.value b C D x h s w = ∑ w ∈ B, Y.value b C D x h s w := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro w hw ht
    by_contra he
    exact he (hu s hs w (Finset.mem_filter.mpr ⟨hl s hs w he,
      fun hm => ht (Finset.mem_filter.mpr ⟨hw,hm⟩)⟩) (Finset.mem_filter.mp hw).2)
  have he : (∑ w ∈ Y.spacedWords r, Y.value b C D x h s w) +
      (∑ w ∈ B, Y.value b C D x h s w) = ∑ w, Y.value b C D x h s w :=
    Finset.sum_filter_add_sum_filter_not _ (Y.Spaced r) _
  rw [ha,← he,add_sub_cancel_left,← hb]
  exact hm s hs

end Mesh
end Polygon.Transfer.NormalForm.Sectors
