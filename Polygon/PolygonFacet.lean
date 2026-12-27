import Polygon.CornerRateOriented
import Polygon.OrbitMark
import Polygon.CornerRateFiniteBundle

/-! # Normal fans of a convex hull

A recorded direction of the surface area measure cannot expose just a
single vertex of a finite convex hull. We use the definition of the
measure through regular normals, without sorting the vertices. -/
noncomputable section
namespace Polygon.CornerRate.Polytope
open Set Real MeasureTheory Filter Topology Tangential Metric

variable {K : Body} {V : Finset Plane} {θ : ℝ}

lemma support_of_max (hh : convexHull ℝ (↑V : Set Plane) = K.pts)
    {x : Plane} (hx : x ∈ V) (hu : ∀ y ∈ V, face θ y ≤ face θ x) :
    face θ x = support K.pts θ := by
  rw [← hh,finite_support V ⟨x,hx⟩]
  exact le_antisymm (Finset.le_sup' (fun y => face θ y) hx) (Finset.sup'_le _ _ hu)

lemma regular_excludes_interval {x : Plane} {a d : ℝ} (h : RegularNormal K.pts a)
    (hd : 0 < d) (hd' : d < π)
    (h₀ : face a x = support K.pts a)
    (hm : face (a-d) x = support K.pts (a-d))
    (hp : face (a+d) x = support K.pts (a+d)) : False := by
  obtain ⟨y,hy,he,hu⟩ := h
  have identity (z : Plane) : face (a-d) z + face (a+d) z = 2 * cos d * face a z := by
    simp only [face, LinearMap.coe_mk, AddHom.coe_mk, sin_sub, cos_sub, sin_add, cos_add]
    ring
  have heq : face (a-d) y + face (a+d) y = face (a-d) x + face (a+d) x := by
    rw [identity,identity,he,h₀]
  rw [hm,hp] at heq
  have hpy : face (a+d) y = support K.pts (a+d) := by
    linarith only [heq,(figure_body K).bound (a-d) y hy,(figure_body K).bound (a+d) y hy]
  have hs := sin_pos_of_pos_of_lt_pi hd hd'
  rcases hu _ hpy with h|h
  all_goals
    have hx := LinearMap.congr_fun h (ray 1 (a + π/2))
    simp only [LinearMap.neg_apply, Tangential.eval, one_mul, show a+d-(a+π/2) = d-π/2 by ring,
      show a-(a+π/2) = -(π/2) by ring, cos_sub_pi_div_two, cos_neg, cos_pi_div_two] at hx
    linarith

lemma recorded_tie (hh : convexHull ℝ (↑V : Set Plane) = K.pts)
    {D : AreaMeasure K.pts} {S : Set ℝ} (recS : Recorded D S) (ht : θ ∈ S)
    {x : Plane} (hx : x ∈ V) (hu : face θ x = support K.pts θ) :
    ∃ y ∈ V, y ≠ x ∧ face θ y = face θ x := by
  by_contra! h
  have hev : ∀ᶠ a in 𝓝 θ, face a x = support K.pts a := by
    have hl : ∀ᶠ a in 𝓝 θ, ∀ y ∈ V, face a y ≤ face a x := by
      refine (eventually_all_finset V).mpr ?_
      intro y hy
      by_cases he : y = x
      · subst y
        exact Eventually.of_forall fun _ => le_rfl
      have hle := ((figure_body K).bound θ y (hh ▸ subset_convexHull ℝ (↑V : Set Plane)
        (show y ∈ (↑V : Set Plane) from hy))).trans_eq hu.symm
      have hc (v : Plane) : Continuous (fun a => face a v) := by
        simp only [face,LinearMap.coe_mk,AddHom.coe_mk]; fun_prop
      exact (isOpen_lt (hc y) (hc x) |>.eventually_mem (hle.lt_of_ne (h y hy he))).mono
        fun _ h' => le_of_lt h'
    exact hl.mono fun _ ha => support_of_max hh hx ha
  obtain ⟨ε,hε,hball⟩ := Metric.eventually_nhds_iff.mp hev
  apply (recS θ ht (ε/2) (half_pos hε)).ne'
  refine measure_mono_null ?_ (ae_iff.mp D.regular)
  rintro u ⟨a,ha,hu'⟩ hr
  have har : RegularNormal K.pts a := by
    unfold RegularNormal
    rw [← face_support_congr hu',← hu']
    exact hr
  rw [mem_ball,Real.dist_eq,abs_lt] at ha
  obtain ⟨d,hd,hd'⟩ := exists_between (lt_min (half_pos hε) Real.pi_pos)
  apply regular_excludes_interval (x := x) har hd (lt_min_iff.mp hd').2
  all_goals apply hball; rw [Real.dist_eq,abs_lt]; constructor <;>
    linarith only [ha.1,ha.2,hd,(lt_min_iff.mp hd').1]

end Polygon.CornerRate.Polytope
