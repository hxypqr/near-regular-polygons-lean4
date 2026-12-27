import Polygon.TailFanActual

/-! Radial coordinates identify the frontier of a centered polygon
with the union of its marked segments. The argument needs only positive
orientation and the strict supporting-line inequalities. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Selection OrbitMark OrbitFactor Filter Topology

variable {n : ℕ} [NeZero n]

structure OrientedHull (v : Fin n → Plane) : Prop where
  center : ∑ i, v i = 0
  orientation : ∀ i, 0 < wedge (v i) (v (i+1))
  strict : ∀ i j : Fin n, j ≠ i → j ≠ i+1 →
    wedge (v i) (v j) + wedge (v j) (v (i+1)) < wedge (v i) (v (i+1))

lemma oriented_hulls (hn : 3 ≤ n) :
    ∀ᶠ p in 𝓝 (0 : space n), OrientedHull (displaced p) := by
  filter_upwards [oriented hn, support hn] with p hp hq
  exact ⟨centered hn p, hp, hq⟩

namespace OrientedHull

def line (v : Fin n → Plane) (i : Fin n) : Plane →ₗ[ℝ] ℝ where
  toFun x := (wedge (v i) x + wedge x (v (i+1))) / wedge (v i) (v (i+1))
  map_add' := by intro x y; simp [wedge]; ring
  map_smul' := by intro a x; simp [wedge]; ring

variable {v : Fin n → Plane} (h : OrientedHull v)
include h

lemma ends (i : Fin n) : line v i (v i) = 1 ∧ line v i (v (i+1)) = 1 := by
  have he (x : Plane) : wedge x x = 0 := by unfold wedge; ring
  simp [line, he, (h.orientation i).ne']

lemma off (i j : Fin n) (h₀ : j ≠ i) (h₁ : j ≠ i+1) : line v i (v j) < 1 :=
  (div_lt_one (h.orientation i)).mpr (h.strict i j h₀ h₁)

lemma bound (i j : Fin n) : line v i (v j) ≤ 1 := by
  by_cases h₀ : j = i
  · rw [h₀, (h.ends i).1]
  by_cases h₁ : j = i+1
  · rw [h₁, (h.ends i).2]
  exact (h.off i j h₀ h₁).le

theorem hull_iff (x : Plane) :
    x ∈ convexHull ℝ (range v) ↔ ∀ i, line v i x ≤ 1 := by
  constructor
  · intro hx i
    refine convexHull_min ?_ (convex_halfSpace_le (line v i).isLinear 1) hx
    rintro _ ⟨j, rfl⟩
    exact h.bound i j
  intro hx
  obtain ⟨i, h₁, h₂⟩ := crossing v h.center x
  exact cell_hull v h.center i (in_triangle (h.orientation i) h₁ h₂
    ((div_le_one (h.orientation i)).mp (hx i)))

theorem interior_iff (x : Plane) :
    x ∈ interior (convexHull ℝ (range v)) ↔ ∀ i, line v i x < 1 := by
  constructor
  · intro hx i
    have hs : Function.Surjective (line v i) := by
      intro t
      exact ⟨t • v i, by rw [map_smul, (h.ends i).1, smul_eq_mul, mul_one]⟩
    have hm : MapsTo (line v i) (convexHull ℝ (range v)) (Iic 1) :=
      fun z hz => (h.hull_iff z).mp hz i
    have h' := ((line v i).isOpenMap_of_finiteDimensional hs).mapsTo_interior hm hx
    rw [interior_Iic] at h'
    exact h'
  intro hx
  apply mem_interior_iff_mem_nhds.mpr
  have he : ∀ᶠ z in 𝓝 x, ∀ i, line v i z < 1 := by
    refine eventually_all.mpr fun i => ?_
    exact (line v i).continuous_of_finiteDimensional.continuousAt.eventually
      (gt_mem_nhds (hx i))
  exact he.mono fun z hz => (h.hull_iff z).mpr fun i => (hz i).le

lemma line_segment (i : Fin n) {x : Plane} (hx : x ∈ segment ℝ (v i) (v (i+1))) :
    line v i x = 1 := by
  obtain ⟨a, b, _, _, hab, rfl⟩ := hx
  rw [map_add, map_smul, map_smul, (h.ends i).1, (h.ends i).2,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, hab]

theorem frontier_eq :
    frontier (convexHull ℝ (range v)) = ⋃ i, segment ℝ (v i) (v (i+1)) := by
  have hc := ((finite_range v).isCompact_convexHull ℝ).isClosed
  ext x
  rw [frontier, hc.closure_eq, Set.mem_sdiff, mem_iUnion]
  constructor
  · rintro ⟨hx, hn⟩
    obtain ⟨i, hi, hi'⟩ := crossing v h.center x
    let a := wedge x (v (i+1)) / wedge (v i) (v (i+1))
    let b := wedge (v i) x / wedge (v i) (v (i+1))
    have ha : 0 ≤ a := div_nonneg hi' (h.orientation i).le
    have hb : 0 ≤ b := div_nonneg hi (h.orientation i).le
    have he : a • v i + b • v (i+1) = x := cramer (h.orientation i).ne' x
    have hw := (h.hull_iff x).mp hx i
    rw [← he, map_add, map_smul, map_smul, (h.ends i).1, (h.ends i).2,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hw
    refine ⟨i,a,b,ha,hb,hw.eq_or_lt.resolve_right ?_,he⟩
    intro hlt
    apply hn
    refine (h.interior_iff x).mpr fun j => ?_
    rw [← he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    exact (add_le_add (mul_le_of_le_one_right ha (h.bound j i))
      (mul_le_of_le_one_right hb (h.bound j (i+1)))).trans_lt hlt
  rintro ⟨i, hi⟩
  refine ⟨segment_subset_convexHull (mem_range_self i) (mem_range_self (i+1)) hi, ?_⟩
  exact fun hx => ((h.interior_iff x).mp hx i).ne (h.line_segment i hi)

end OrientedHull
end Polygon.Tail.Fan

