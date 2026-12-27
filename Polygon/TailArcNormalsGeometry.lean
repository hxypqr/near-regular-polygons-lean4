import Polygon.TailArcNormalsLift

/-! The normalized edge equations are exactly the supporting
half-planes of the actual marked body. -/
noncomputable section
namespace Polygon.Tail.Fan
open Set Filter Topology Real CornerRate Tangential OrbitMark OrbitFactor
open scoped ContDiff
variable {n : ℕ} [NeZero n] {R : Body}

private lemma frame_wedge (a : ℝ) (x y : Plane) :
    face a x * tangent a y - tangent a x * face a y = Selection.wedge x y := by
  simp only [Selection.wedge, tangent, face, LinearMap.coe_mk, AddHom.coe_mk,
    cos_add_pi_div_two, sin_add_pi_div_two]
  linear_combination (x 0 * y 1 - x 1 * y 0) * sin_sq_add_cos_sq a

structure NormalGeometry (K : Body) (p : space n) : Prop where
  hull : K.pts = {x | ∀ i, face (theta p i) x ≤ CornerRate.support K.pts (theta p i)}
  ends : ∀ i, face (theta p i) (displaced p i) = CornerRate.support K.pts (theta p i) ∧
    face (theta p i) (displaced p (i+1)) = CornerRate.support K.pts (theta p i)
  positive : ∀ i, 0 < CornerRate.support K.pts (theta p i)
  length : ∀ i, tangent (theta p i) (chord p i) =
    dist (displaced p i) (displaced p (i+1))
  side_pos : ∀ i, 0 < dist (displaced p i) (displaced p (i+1))

theorem normal_geometry (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ p in 𝓝 (0 : space n), NormalGeometry (body hn hR p) p := by
  filter_upwards [oriented_hulls hn, chord_coordinates hn, body_actual hn hR]
    with p hp hc hb
  let K := body hn hR p
  let v := displaced p
  let L := fun i => tangent (theta p i) (chord p i)
  have hK : K.pts = convexHull ℝ (range v) := hb
  have hl (i : Fin n) : 0 < L i := (hc i).2
  have he (i) (x : Plane) : face (theta p i) x * L i =
      Selection.wedge (v i) x + Selection.wedge x (v (i+1)) := by
    have h := frame_wedge (theta p i) x (chord p i)
    rw [(hc i).1, mul_zero, sub_zero] at h
    refine h.trans ?_
    simp only [chord, Selection.wedge, PiLp.sub_apply, v]
    ring
  have he' (i) : face (theta p i) (v i) * L i = Selection.wedge (v i) (v (i+1)) := by
    rw [he, show Selection.wedge (v i) (v i) = 0 by unfold Selection.wedge; ring, zero_add]
  have hi (i : Fin n) (x : Plane) :
      OrientedHull.line v i x ≤ 1 ↔ face (theta p i) x ≤ face (theta p i) (v i) := by
    change (_ + _) / Selection.wedge (v i) (v (i+1)) ≤ 1 ↔ _
    rw [div_le_one (hp.orientation i), ← he, ← he', mul_le_mul_iff_left₀ (hl i)]
  have hmem (x : Plane) : x ∈ K.pts ↔ ∀ i, face (theta p i) x ≤ face (theta p i) (v i) := by
    rw [hK, hp.hull_iff]
    exact forall_congr' fun i => hi i x
  have hs (i) : CornerRate.support K.pts (theta p i) = face (theta p i) (v i) := by
    apply IsGreatest.csSup_eq
    refine ⟨mem_image_of_mem _ ?_, ?_⟩
    · rw [hK]
      exact subset_convexHull ℝ _ (mem_range_self i)
    rintro _ ⟨x, hx, rfl⟩
    exact (hmem x).mp hx i
  have hd (i) : L i = dist (v i) (v (i+1)) := by
    have h := frame_norm (theta p i) (chord p i)
    rw [(hc i).1, zero_pow (by decide : 2 ≠ 0), add_zero] at h
    rw [dist_comm, dist_eq_norm]
    exact (sq_eq_sq₀ (hl i).le (norm_nonneg _)).mp h
  change NormalGeometry K p
  constructor
  · ext x
    simp only [mem_setOf_eq, hs, hmem]
  · intro i
    have h := (hc i).1
    rw [chord, map_sub, sub_eq_zero] at h
    rw [hs]
    exact ⟨rfl, h⟩
  · intro i
    rw [hs]
    apply pos_of_mul_pos_left _ (hl i).le
    rw [he']
    exact hp.orientation i
  · exact hd
  exact fun i => (hl i).trans_eq (hd i)

end Polygon.Tail.Fan

