import Polygon.TailArcNormalsCycle
import Polygon.TailArcNormalsGeometry
import Polygon.TailArcMixedBase

/-! A marked hull has an actual cyclic normal fan. Its adjacent support
intersections are exactly the given marked vertices, and the signed
length operator equals Euclidean edge length. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Filter Topology Real CornerRate Tangential OrbitMark OrbitFactor
open scoped ContDiff
variable {n : ℕ} [NeZero n] {R : Body}

structure NormalData (K : Body) (p : space n) : Prop extends
    NormalGeometry K p, NormalOrder p

theorem normal_data (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ p in 𝓝 (0 : space n), NormalData (body hn hR p) p := by
  filter_upwards [normal_geometry hn hR, normal_order hn] with p hg ho
  exact ⟨hg, ho⟩

lemma delta_limit (hn : 3 ≤ n) :
    Tendsto (delta (n := n)) (𝓝 0) (𝓝 (fun _ => turn n)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [delta_zero hn i] using (delta_continuous hn i).tendsto

lemma theta_limit (hn : 3 ≤ n) :
    Tendsto (theta (n := n)) (𝓝 0) (𝓝 CornerRate.normal) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [theta_zero hn i] using (theta_continuous hn i).tendsto

lemma distance_limit (hn : 3 ≤ n) (i : Fin n) :
    Tendsto (fun p : space n => dist (displaced p i) (displaced p (i+1))) (𝓝 0) (𝓝 1) := by
  have hc : Continuous (fun p : space n => dist (displaced p i) (displaced p (i+1))) := by
    unfold displaced
    fun_prop
  have h : dist (displaced (0 : space n) i) (displaced 0 (i+1)) = 1 := by
    have he := frame_norm (normal i) (chord (0 : space n) i)
    rw [(reference_chord hn i).1, (reference_chord hn i).2] at he
    rw [dist_comm, dist_eq_norm]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    change ‖chord (0 : space n) i‖^2 = 1^2
    linarith
  exact h ▸ hc.tendsto 0

lemma normal_cutoff (hn : 3 ≤ n) {a : ℝ} (ha : a < regularCut n) :
    ∀ᶠ p in 𝓝 (0 : space n), ∀ i, a * (CornerRate.factor (delta p (i-1)) + CornerRate.factor (delta p i)) <
      2 * dist (displaced p i) (displaced p (i+1)) := by
  have hh := tendsto_pi_nhds.mp (delta_limit hn)
  exact uniform_cut hn ha (ℓ := fun p i => dist (displaced p i) (displaced p (i+1)))
    (δ := fun p i => delta p (i-1)) (ε := delta) (distance_limit hn)
    (fun i => hh (i-1)) hh

namespace NormalData
variable {K : Body} {p : space n} (h : NormalData K p)

def order : Cyclic (theta p) (delta p) := h.toNormalOrder.order

lemma next (i : Fin n) : h.order.next i = i+1 := rfl

lemma prev (i : Fin n) : h.order.next.symm i = i-1 := by
  apply h.order.next.injective
  rw [Equiv.apply_symm_apply, h.next, sub_add_cancel]

include h in
lemma shape : K.pts = fanOuter (theta p) K.pts := h.hull

lemma vertex (i : Fin n) :
    h.order.sideVertex (fun j => CornerRate.support K.pts (theta p j)) i =
      displaced p (i+1) := by
  have hs := h.order.gap_sin_pos i
  have hd : 0 < sin ((theta p i + delta p i) - theta p i) := by
    rw [add_sub_cancel_left]
    exact hs
  apply Tangential.pair_injective hd
  · rw [h.order.vertex_face, (h.ends i).2]
  rw [h.order.forward, h.order.vertex_next, h.next, (h.ends _).1]

lemma edgeLength (i : Fin n) :
    h.order.edgeLength (fun j => CornerRate.support K.pts (theta p j)) i =
      dist (displaced p i) (displaced p (i+1)) := by
  let H := fun j => CornerRate.support K.pts (theta p j)
  have h₁ := h.order.vertex_tangent H i
  have h₂ := h.order.vertex_prev_tangent H i
  have hv (j) : h.order.sideVertex H j = displaced p (j+1) := h.vertex j
  rw [hv] at h₁
  rw [hv, h.prev, sub_add_cancel] at h₂
  change h.order.edgeLength H i = _
  rw [← h.length, chord, map_sub, h₁, h₂, Cyclic.edgeLength, sub_neg_eq_add, add_comm]

include h in
lemma width (i : Fin n) :
    edgeWidth (CornerRate.support K.pts) (theta p i) (delta p (i-1)) (delta p i) =
      dist (displaced p i) (displaced p (i+1)) := by
  rw [← h.edgeLength, h.order.edge_support, Cyclic.left, Cyclic.right, h.prev, edgeWidth,
    add_comm]

end NormalData
end Polygon.Tail.Fan

