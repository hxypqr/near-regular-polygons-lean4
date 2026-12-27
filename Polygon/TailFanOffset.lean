import Polygon.TailFanCones

/-! # Linear displacement of each sector

The operator on each cone is linear in the marking. Thus every
local displacement has Lipschitz constant at most one half on
one common neighbourhood of the origin. -/
noncomputable section
namespace Polygon
namespace Tail.Fan
open OrbitMark Filter Topology Set
open scoped NNReal

variable {n : ℕ} [NeZero n]

def offset (i : Fin n) : space n →ₗ[ℝ] (Plane →L[ℝ] Plane) where
  toFun p := (forward p i - LinearMap.id).toContinuousLinearMap
  map_add' p q := by
    ext x c
    simp [forward]
    ring
  map_smul' a p := by
    ext x c
    simp [forward]
    ring

lemma offset_apply (p : space n) (i : Fin n) (x : Plane) :
    offset i p x = forward p i x - x := rfl

private theorem local_bound {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (A : E →ₗ[ℝ] (Plane →L[ℝ] Plane)) :
    ∀ᶠ p in 𝓝 (0 : E), LipschitzWith (1/2) (A p) := by
  have h := A.continuous_of_finiteDimensional.norm.tendsto 0
  rw [map_zero,norm_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with p hp
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  refine ((A p).le_opNorm _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  simpa using (show ‖A p‖ < 1/2 from hp).le

theorem offset_small :
    ∀ᶠ p in 𝓝 (0 : space n), ∀ i : Fin n, LipschitzWith (1/2) (offset i p) :=
  eventually_all.mpr fun i => local_bound (E:=↥(space n)) (offset i)

def index (hn : 3 ≤ n) (x : Plane) : Fin n :=
  Classical.choose (crossing _ (vertex_sum hn) x)

lemma index_mem (hn : 3 ≤ n) (x : Plane) : x ∈ sector (index hn x) :=
  Classical.choose_spec (crossing _ (vertex_sum hn) x)

def displacement (hn : 3 ≤ n) (p : space n) (x : Plane) : Plane :=
  offset (index hn x) p x

theorem displacement_sector (hn : 3 ≤ n) (p : space n) (i : Fin n) {x : Plane}
    (hx : x ∈ sector i) : displacement hn p x = offset i p x := by
  rw [displacement,offset_apply,offset_apply,forward_agree hn p (index_mem hn x) hx]

theorem displacement_cell (hn : 3 ≤ n) (p : space n) (i : Fin n) (x : Plane)
    (hx : x ∈ Physical.cell i) : x + displacement hn p x = forward p i x := by
  rw [displacement_sector hn p i (cell_sector hn i hx),offset_apply]
  abel

theorem displacement_local (hn : 3 ≤ n) :
    ∀ᶠ p in 𝓝 (0 : space n), ∀ i : Fin n,
      LipschitzOnWith (1/2) (displacement hn p) (sector i) := by
  filter_upwards [offset_small] with p hp i x hx y hy
  rw [displacement_sector hn p i hx,displacement_sector hn p i hy]
  exact hp i x y

end Tail.Fan
end Polygon
