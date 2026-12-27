import Polygon.OrbitRouteClear

/-! # Strict visits of a beam under perturbations of the polygon and both samples -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Beam
open Real Filter Topology Set Metric Tail.Fan CornerRate OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet.Spectral
variable {N : ℕ} [NeZero N] {d : ℝ} {W : Slab} {L : Beam N}

def StrictReady (L : Beam N) (d : ℝ) :=
  ∃ U : Bool → Set Rays, (∀ b, StrictBand L.time d (U b)) ∧
    ∀ᶠ z in 𝓝 (0:space N), ∀ x ∈ closedBall L.start d, ∀ y ∈ closedBall L.stop d,
      ∀ b, readings L.edge x y z b ∈ U b

theorem strict_ready (hn : 3 ≤ N) (hx : L.start ≠ point (L.edge+1) 0)
    (hy : L.stop ≠ point (L.edge+1) 0)
    (ht : cornerTime 0 L.edge L.start L.stop = L.time)
    (hl : ∀ b, Legal (readings L.edge L.start L.stop 0 b).1) :
    ∀ᶠ d in 𝓝 (0:ℝ), StrictReady L d := by
  have hx' := frame_nonzero 0 L.edge hx
  have hy' := frame_nonzero 0 L.edge hy
  have hh : ∀ᶠ d in 𝓝 (0:ℝ), ∀ b, ∃ U ∈ 𝓝 (readings L.edge L.start L.stop 0 b),
      StrictBand L.time d U := by
    refine eventually_all.mpr fun b => strict_band (hl b) (norm_pos_iff.mpr hx')
      (norm_pos_iff.mpr hy') ?_
    change ‖centerFrame 0 L.edge L.start‖+‖centerFrame 0 L.edge L.stop‖ = L.time
    rwa [point_lens,point_lens]
  obtain ⟨r,(hr : 0 < r),h⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from
    self_mem_nhdsWithin).and (hh.filter_mono nhdsWithin_le_nhds)).exists
  choose U hU h' using h
  obtain ⟨a,ha,ha'⟩ := moving_pair hn L.edge hx' hy' hU
  filter_upwards [eventually_le_nhds ha,eventually_le_nhds hr] with d hd hd'
  refine ⟨U,fun b => ?_,?_⟩
  · obtain ⟨hc,hv,hs,S,hg⟩ := h' b
    exact ⟨hc,hv,hs,S,fun z hz j hj =>
      ⟨(hg z hz j hj).1,(hg z hz j hj).2.trans (by linarith)⟩⟩
  filter_upwards [ha'] with z hz x hx y hy
  exact hz x (closedBall_subset_closedBall hd hx) y (closedBall_subset_closedBall hd hy)

def diffracted (L : Beam N) (W : Slab) (z : space N) (x y : Plane) (h p t : ℝ) :=
  W.delayPair (readings L.edge x y z) h p t

theorem StrictReady.rapid (H : L.StrictReady d) (hw : L.time-d < W.lo) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ z in 𝓝 (0:space N), ∀ {K : Body},
      Tail.Fan.NormalData K z → ∀ x ∈ closedBall L.start d, x ∈ interior K.pts →
      ∀ y ∈ closedBall L.stop d, y ∈ interior K.pts → ∀ h p t : ℝ,
        |p/h|^j * ‖L.actual W z x y h p t - L.diffracted W z x y h p t‖ ≤ C := by
  obtain ⟨U,hU,hu⟩ := H
  obtain ⟨C,hC,h⟩ := strict_pair hU hw j
  refine ⟨C,hC,?_⟩
  filter_upwards [hu] with z hz
  intro K G x hx hx' y hy hy' u p t
  rw [actual,Temporal.bare_eq]
  exact h _ (G.gap L.edge)
    _ ((in_sector G L.edge x).mp (interior_mono (body_sector G L.edge) hx'))
    _ ((in_sector G L.edge y).mp (interior_mono (body_sector G L.edge) hy'))
    (hz x hx y hy) u p t

end Polygon.Transfer.NormalForm.Sectors.Beam
