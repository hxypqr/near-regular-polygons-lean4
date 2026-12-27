import Polygon.OrbitDensityFold

/-! # The actual moving gate on a chart at a flat join -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh CornerPlan Longitudinal Shear Shear.Billiard Shear.Billiard.Angular
open scoped Classical ContDiff Fin.CommRing
namespace Mesh.Center
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
variable (c : Y.Center) (F : Mobile Y Z)
open Coherent.Moving Metric Unfold
variable {m : Fin (c.S.degree+1) → Option (Fin N)} {r δ d : ℝ}

def wallGate (m : Fin (c.S.degree+1) → Option (Fin N)) (a : ℝ) : c.Gate :=
  fun z y => (a:ℂ) * Unfold.gate F c.w m z y

lemma wallGate_real (a : ℝ) : c.RealGate (c.wallGate F m a) := by
  intro y
  unfold wallGate
  rw [← gate_real F c.w m 0 y,← Complex.ofReal_mul,Complex.ofReal_re]

lemma wallGate_touch (hr : c.Room (c.V,c.p))
    (hm : ∀ j i, m j = some i → c.V j ∈ Shear.Billiard.edge 0 i)
    {z : space N} (hz : F.Ready z)
    {y : Fin (c.S.degree+1) → Plane} (hy : Unfold.gate F c.w m z y ≠ 0) :
    c.Touch y := by
  have h : ∀ j, c.V j ∈ interior R.pts → y j ∈ Y.A.supports (c.w j) := by
    intro j hj
    have he := gate_active F hz hy j
    cases hu : m j with
    | none => rwa [hu,foldSite] at he
    | some i => exact (((Shear.Billiard.regular hn hR).edge_mem (hm j i hu)).2 hj).elim
  intro i hi
  exact ⟨h _ (hr i hi).1,h _ (hr i hi).2⟩

theorem wallGate_enclosed (hr : c.Room (c.V,c.p)) (a : ℝ)
    (hd : 0 < d) (hδ : δ ≤ d/2)
    (hs : ∀ j, Y.A.supports (c.w j) ⊆ closedBall (c.V j) δ)
    (hm : ∀ j i, m j = some i → c.V j ∈ Shear.Billiard.edge 0 i) :
    c.Enclosed (c.wallGate F m a) d := by
  filter_upwards [F.ready,gate_support F hd hs hδ hm] with z hz he y hy
  have hg : Unfold.gate F c.w m z y ≠ 0 := right_ne_zero_of_mul hy
  exact ⟨c.wallGate_touch F hr hm hz hg,he y hg⟩

theorem wallGate_smooth (a : ℝ)
    (hc : ∀ i, diskChart 0 R (c.V i) r (m i)) (hd : d < r)
    (v : CycleSpace c.S.degree) (hv : v ∈ c.patch d) :
    ∀ᶠ q in 𝓝 ((0:ℝ),(0:space N),v), ContDiffAt ℝ ∞
      (fun q : c.Field => c.wallGate F m a q.2.1 q.2.2.1) q := by
  have hu : ∀ i, v.1 i ∈ ball (c.V i) r := fun i => mem_ball.mpr
    ((dist_le_pi_dist v.1 c.V i).trans_lt (((show dist v.1 c.V ≤ d by
      have h := mem_closedBall.mp hv.1
      rw [Prod.dist_eq, max_le_iff] at h
      exact h.1)).trans_lt hd))
  filter_upwards [gate_smooth F hc c.w v hu] with q hq using contDiffAt_const.mul hq

end Mesh.Center
end Polygon.Transfer.NormalForm.Sectors
