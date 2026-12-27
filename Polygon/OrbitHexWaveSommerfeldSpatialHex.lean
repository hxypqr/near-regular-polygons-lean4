import Polygon.OrbitHexWaveSommerfeldSpatialKernels
import Polygon.OrbitHexWaveSommerfeldSlabPaths

/-! The closed spatial integral associated with each six-sided route. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Charts
open Real Filter Topology MeasureTheory Set Tail Tail.Fan Transfer NormalForm.Cone OrbitMark OrbitFactor Window

variable {K : Body} {C D : Cutoff} {W : Slab} {p : space 6} {h ρ t : ℝ} {A : Layout}

def Layout.kernel (A : Layout) (K : Body) (p : space 6) (W : Slab) (C : Cutoff) (h t : ℝ)
    (i : Fin A.count) : SpatialKernel :=
  Region.slabKernel K W C h t (delta p (A.edge i)) (Region.chart p (A.edge i)) (A.m i)

def Layout.loop (A : Layout) (K : Body) (p : space 6) (W : Slab) (C D : Cutoff) (h t : ℝ)
    (n : ℕ) (w : Fin (n+1) → Fin A.count) :=
  Window.loop (A.kernel K p W D h t) (A.kernel K p W C h t) n w

theorem Layout.Valid.kernels (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hm : ∀ i, Measurable (A.m i).f)
    (hw : W.hi < 2*ρ) (hc : Away C) (hh : 0 < h) (t : ℝ) :
    Kernels (A.slab p W C h t) (A.kernel K p W C h t) := by
  have hρ : 0 < ρ := by linarith [W.pos,W.ordered]
  have hf : Family K A.m W h t (fun D => A.slab p W D h t) :=
    ⟨H.2.1,fun {_} hD => H.slab_eq N hw hD hh t⟩
  refine Window.Family.kernels (δ:=fun i => delta p (A.edge i))
    (T:=fun i => Region.chart p (A.edge i)) hf hc
    (fun i => N.order.gap _) (fun i => (Region.preserving _).measurable)
    (fun i => ⟨_,_,H.1 i⟩) hm (fun i => ?_)
  let j := A.edge i
  let U := Region.sector (displaced p) j
  refine ⟨U.smoothWindow (H.1 i) hρ W hc h t,fun v g hg => ?_⟩
  exact (U.weak_band (N.order.gap j) (Region.preserving (Region.chart p j))
    (fun a x y => by rw [Region.sector_kernel N,Region.chart_apply,Region.chart_apply])
    (H.1 i) hρ W hc hh t v g hg).2

theorem Layout.Valid.trace (H : A.Valid K (displaced p) ρ)
    (N : Tail.Fan.NormalData K p) (hm : ∀ i, Measurable (A.m i).f)
    (hw : W.hi < 2*ρ) (hc : Away C) (hd : Away D) (hh : 0 < h) (t : ℝ)
    {ι : Type} (b : HilbertBasis ι ℂ Ambient)
    {n : ℕ} (hn : 1 ≤ n) (w : Fin (n+1) → Fin A.count) :
    spatialTrace b (A.route p W C D h t n w) = A.loop K p W C D h t n w :=
  (H.kernels N hm hw hd hh t).trace (H.kernels N hm hw hc hh t) b hn w

end Polygon.Hexagon.Packet.Spectral.Charts
