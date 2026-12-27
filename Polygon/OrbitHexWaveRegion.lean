import Polygon.OrbitHexWavePatchActualHalf

/-! Exhaustion by bounded convex bodies gives a canonical local wave
group on a possibly unbounded region. After a spatial mask, the
sequence is eventually constant in operator norm on every bounded
interval of times. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral
open Real Filter Topology MeasureTheory Metric Set Tail Transfer

structure Region where
  pts : Set Plane
  closed : IsClosed pts
  convex : Convex ℝ pts
  inside : (interior pts).Nonempty

namespace Region
variable (S : Region)

def center : Plane := S.inside.choose

def cap (n : ℕ) : Body where
  pts := S.pts ∩ closedBall S.center ((n:ℝ)+1)
  compact := (isCompact_closedBall _ _).inter_left S.closed
  convex := S.convex.inter (convex_closedBall ..)
  inside := by
    refine ⟨S.center,?_⟩
    rw [interior_inter]
    exact ⟨S.inside.choose_spec,mem_interior_iff_mem_nhds.mpr
      (closedBall_mem_nhds _ (by positivity))⟩

def Near (K : Body) (c : Plane) (R : ℝ) : Prop :=
  ∀ x, dist x c < R → (x ∈ K.pts ↔ x ∈ S.pts)

theorem capture (c : Plane) (R : ℝ) : ∀ᶠ n : ℕ in atTop, S.Near (S.cap n) c R := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (R + dist c S.center))] with n hn x hx
  refine ⟨fun h => h.1,fun h => ⟨h,mem_closedBall.mpr ?_⟩⟩
  linarith [dist_triangle x c S.center]

/-- Twice the cosine propagator with a bounded spatial input. -/
def wave (m : FilterMask) (t : ℝ) : Operators Ambient :=
  limUnder atTop (fun n => padded (S.cap n) (doubleCos (S.cap n) t) * m.multiplier)

/-- Localized time integral of the cosine propagator, with the same
normalization as the physical propagator. -/
def window (m : FilterMask) {D : Cutoff} (hd : Away D) (h δ t : ℝ) : Operators Ambient :=
  limUnder atTop (fun n => padded (S.cap n) (localCos (S.cap n) hd t h δ) * m.multiplier)

variable {S} {K Q : Body} {c : Plane} {R r δ : ℝ} {m : FilterMask}

theorem Near.agree (g : S.Near K c R) (g' : S.Near Q c R) : Agreement K Q c R :=
  Agreement.of_points fun x hx => (g x hx).trans (g' x hx).symm

theorem Near.wave (g : S.Near K c R) (hm : m.InBall c r) (hr : 0 < r)
    {t : ℝ} (ht : r + |t| < R) :
    S.wave m t = padded K (doubleCos K t) * m.multiplier := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.capture c R] with n hn using (g.agree hn).padded_cosine hm hr ht

theorem Near.window (g : S.Near K c R) (hm : m.InBall c r) (hr : 0 < r)
    (hd : 0 < δ) {t : ℝ} (ht : r+(|t|+δ) ≤ R) {D : Cutoff} (hD : Away D) (h : ℝ) :
    S.window m hD h δ t = padded K (localCos K hD t h δ) * m.multiplier := by
  apply Tendsto.limUnder_eq
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [S.capture c R] with n hn using (g.agree hn).padded_local hm hr hd ht hD h

end Region
end Polygon.Hexagon.Packet.Spectral
