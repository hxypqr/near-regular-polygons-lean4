import Polygon.OrbitSpatialSelect

/-! # Classify whole masks before summing the propagators -/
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

def nearTip (r : ℝ) (i : Fin Y.A.count) :=
  ∀ x ∈ Y.A.supports i, ¬ InteriorCut N r x

def Spaced (r : ℝ) (w : Y.Word) :=
  ∀ i, Y.nearTip r (w i) → ¬ Y.nearTip r (w (previous i))

lemma far_support (hε : 4 * Y.ε ≤ r) {i : Fin Y.A.count}
    (hi : ¬ Y.nearTip r i) {x : Plane} (hx : x ∈ Y.A.supports i) :
    InteriorCut N (r/2) x := by
  unfold nearTip at hi
  push Not at hi
  obtain ⟨y,hy,h⟩ := hi
  intro j
  have ha := Metric.mem_closedBall.mp (Y.fine.support _ hx)
  have hb := Metric.mem_closedBall.mp (Y.fine.support _ hy)
  have hc := dist_triangle y (Y.A.c i) x
  rw [dist_comm (Y.A.c i) x] at hc
  linarith [h j,dist_triangle y x (tip j)]

lemma spaced_support (H : Y.ClearMesh r) {x : space N} {s : ℝ}
    {w : Y.Word} (hw : w ∈ Y.retained) {z : CycleSpace P.n}
    (he : Y.integrand C D x h s w z ≠ 0) : Y.Spaced r w := by
  have ha := Y.integrand_support he
  intro i hi hp
  exact (H w hw z.1 ha i).elim (hp _ (ha _)) (hi _ (ha _))

theorem unspaced_zero (H : Y.ClearMesh r) (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, ∀ w ∈ Y.retained, ¬ Y.Spaced r w →
      Y.value b C D x h s w = 0 := by
  filter_upwards [Y.exact_integral b hc hd x,Y.joint C D x] with h he hj s hs w hw hn'
  have hv (z : CycleSpace P.n) : Y.integrand C D x h s w z = 0 :=
    not_ne_iff.mp fun hz => hn' (Y.spaced_support H hw hz)
  rw [he s hs w,(hj s hs w).2]
  simp only [hv,integral_zero]

end Mesh
end Polygon.Transfer.NormalForm.Sectors
