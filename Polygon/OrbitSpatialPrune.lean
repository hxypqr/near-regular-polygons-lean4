import Polygon.OrbitSpatialSingle
import Polygon.OrbitSpatialSplit
import Polygon.OrbitHexWaveSommerfeldSpatialPolygon

/-! # Vanishing to all orders for individual off-front words of the moving polygon -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {hn : 3 ≤ N} {hR : Regular N R} {L : ℝ}
    {P : Subdivision hn hR L} (Y : Mesh P)
    {ι : Type} (b : HilbertBasis ι ℂ Ambient)

namespace Mesh

abbrev Word (Y : Mesh P) := Fin (P.n+1) → Fin Y.A.count

def integral (C D : Cutoff) (x : space N) (h s : ℝ) (w : Y.Word) :=
  let K := domain hn hR x h s
  let f := fun E => Y.A.kernel K (h • s • x) Y.W E h P.t
  Window.loop (f D) (f C) P.n w

theorem exact_integral (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w,
      Y.value b C D x h s w = Y.integral C D x h s w := by
  filter_upwards [Cone.along_arc x Y.fine.valid,Cone.along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h hv ho hh s hs w
  have he := (hv s hs).kernels Y.fine.smooth (ho s hs) Y.confined hd hh
  have he' := (hv s hs).kernels Y.fine.smooth (ho s hs) Y.confined hc hh
  exact he.trace he' b (show 1 ≤ P.n by linarith [P.steps]) w

def miss (w : Y.Word) :=
  ∃ i U, Y.W.Rapid U ∧ ∀ᶠ p in 𝓝 (0 : space N), Y.A.separated p w i U

theorem miss_rate (hc : Away C) (hd : Away D) (x : space N) (q : ℝ)
    (w : Y.Word) (hm : Y.miss w) :
    Rate q (fun h s => Y.value b C D x h s w) := by
  obtain ⟨i,U,hU,he⟩ := hm
  obtain ⟨a,ha,hg⟩ := Y.A.safe_near hn hR
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨M,_,hM⟩ := Layout.rapid_loop Y.fine.smooth hc hd ha hU w i j
  apply Rate.lower _ hj.le
  refine ⟨M,?_⟩
  filter_upwards [Y.exact_integral b hc hd x,Cone.along_arc x he,Cone.along_arc x hg,
    self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h ht hu hp hh hl s hs
  rw [ht s hs,Real.rpow_natCast]
  exact hM _ _ (hp s hs) (hu s hs) _ _ hh hl.le

end Mesh
end Polygon.Transfer.NormalForm.Sectors
