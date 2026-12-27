import Polygon.Placement
import Polygon.Reference

/-! # Labelling the vertices after optimal registration

In the direction of each regular vertex, take a support maximizer among
the extreme points. If the registered Hausdorff distance is δ and the
circumradius is r, the squared displacement of this choice is at most
4rδ+δ². Thus the labels are distinct for every sufficiently close
polygon, without passing to a subsequence.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
open Set Metric Filter Topology Real Tangential

variable {n : ℕ} {P R : Body}

theorem extreme_hull (hP : NGon n P) :
    convexHull ℝ (P.pts.extremePoints ℝ) = P.pts := by
  have h := closure_convexHull_extremePoints P.compact P.convex
  rwa [(hP.1.isCompact_convexHull ℝ).isClosed.closure_eq] at h

theorem support (hP : NGon n P) (v : Plane) :
    ∃ z ∈ P.pts.extremePoints ℝ, ∀ x ∈ P.pts, inner ℝ v x ≤ inner ℝ v z := by
  let L := innerₗ Plane v
  obtain ⟨z,hz,h⟩ := hP.1.isCompact.exists_isMaxOn
    (P.compact.extremePoints_nonempty P.nonempty) L.continuous_of_finiteDimensional.continuousOn
  refine ⟨z,hz,?_⟩
  rw [← extreme_hull hP]
  exact fun _ hx => (convexHull_min (fun _ hu => h hu)
    (convex_halfSpace_le L.isLinear (L z))) hx

def optimal (P R : Body) := Classical.choose (gap_attained P R)
def aligned (P R : Body) := place P (optimal P R)

theorem optimal_dist (P R : Body) :
    hausdorffDist (aligned P R).pts R.pts = gap P R :=
  Classical.choose_spec (gap_attained P R)

def vertices (n : ℕ) (P R : Body) (i : Fin n) : Plane := by
  classical
  exact if hp : NGon n P then
    Classical.choose (support (hp.place_body (optimal P R)) (vertex n i))
  else vertex n i

theorem vertices_spec (hP : NGon n P) (R : Body) (i : Fin n) :
    vertices n P R i ∈ (aligned P R).pts.extremePoints ℝ ∧
      ∀ x ∈ (aligned P R).pts, inner ℝ (vertex n i) x ≤
        inner ℝ (vertex n i) (vertices n P R i) := by
  rw [vertices,dif_pos hP]
  exact Classical.choose_spec (support (hP.place_body _) _)

def radius (n : ℕ) := (2*sin (π/n))⁻¹

theorem radius_pos (hn : 3 ≤ n) : 0 < radius n := (geom hn).2.2.1

theorem vertex_norm (hn : 3 ≤ n) (i : Fin n) : ‖vertex n i‖ = radius n := by
  rw [vertex_expr]
  exact ray_norm (radius_pos hn).le _

theorem in_disk (hn : 3 ≤ n) (hR : Regular n R) :
    R.pts ⊆ closedBall (0:Plane) (radius n) := by
  rw [hR.2]
  refine convexHull_min ?_ (convex_closedBall _ _)
  rintro _ ⟨i,rfl⟩
  rw [mem_closedBall,dist_zero_right,vertex_norm hn]

private theorem near (P R : Body) {x : Plane} (hx : x ∈ P.pts) :
    ∃ y ∈ R.pts, dist x y ≤ hausdorffDist P.pts R.pts := by
  obtain ⟨y,hy,he⟩ := R.compact.exists_infDist_eq_dist R.nonempty x
  refine ⟨y,hy,?_⟩
  rw [← he]
  exact infDist_le_hausdorffDist_of_mem hx
    (hausdorffEDist_ne_top_of_nonempty_of_bounded P.nonempty R.nonempty
      P.compact.isBounded R.compact.isBounded)

theorem displacement (hn : 3 ≤ n) (hR : Regular n R) (hP : NGon n P) (i : Fin n) :
    dist (vertices n P R i) (vertex n i) ^ 2 ≤ 4*radius n*gap P R + gap P R ^ 2 := by
  let x := vertex n i
  let z := vertices n P R i
  have hx : x ∈ R.pts := by
    rw [hR.2]
    exact subset_convexHull ℝ _ (mem_range_self i)
  obtain ⟨hz,hm⟩ := vertices_spec hP R i
  obtain ⟨w,hw,hw'⟩ := near R (aligned P R) hx
  rw [hausdorffDist_comm,optimal_dist,dist_eq_norm] at hw'
  obtain ⟨u,hu,hu'⟩ := near (aligned P R) R (extremePoints_subset hz)
  rw [optimal_dist,dist_eq_norm] at hu'
  have hu'' : ‖u‖ ≤ radius n := by simpa using in_disk hn hR hu
  have h1 : ‖z‖ ≤ radius n + gap P R :=
    (norm_le_norm_sub_add z u).trans ((add_le_add hu' hu'').trans_eq (add_comm _ _))
  have h2 := (norm_inner_le_norm (𝕜 := ℝ) x (x-w)).trans
    (mul_le_mul_of_nonneg_left hw' (norm_nonneg _))
  have he : ‖x‖ = radius n := vertex_norm hn i
  rw [Real.norm_eq_abs,inner_sub_right,real_inner_self_eq_norm_sq,he] at h2
  have h3 : inner ℝ x w ≤ inner ℝ x z := hm _ hw
  change dist z x ^ 2 ≤ _
  rw [dist_comm,dist_eq_norm,norm_sub_sq_real,he]
  nlinarith only [le_trans (le_abs_self _) h2,h3,
    pow_le_pow_left₀ (norm_nonneg _) h1 2]

theorem vertices_limit (hn : 3 ≤ n) (hR : Regular n R)
    {K : ℕ → Body} (hK : ∀ j, NGon n (K j)) (ht : Approaches K R) :
    Tendsto (fun j => vertices n (K j) R) atTop (𝓝 (vertex n)) := by
  unfold Approaches at ht
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hu := ((ht.const_mul (4*radius n)).add (ht.pow 2)).sqrt
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_zero] at hu
  exact squeeze_zero (fun _ => dist_nonneg) (fun j =>
    Real.le_sqrt_of_sq_le (displacement hn hR (hK j) i)) hu

theorem eventually_injective (hn : 3 ≤ n) (hR : Regular n R)
    {K : ℕ → Body} (hK : ∀ j, NGon n (K j)) (ht : Approaches K R) :
    ∀ᶠ j in atTop, Function.Injective (vertices n (K j) R) := by
  have h := tendsto_pi_nhds.mp (vertices_limit hn hR hK ht)
  have hu : ∀ᶠ j in atTop, ∀ a b : Fin n, a ≠ b → vertices n (K j) R a ≠ vertices n (K j) R b := by
    refine eventually_all.mpr (fun a => eventually_all.mpr (fun b => ?_))
    by_cases he : a = b
    · simp [he]
    have hx := (h a).dist (h b)
    filter_upwards [hx.eventually (lt_mem_nhds (dist_pos.mpr ((vertex_injective hn).ne he)))]
      with j hj
    exact fun _ => dist_pos.mp hj
  filter_upwards [hu] with j hj a b he
  exact of_not_not (fun h' => hj a b h' he)

theorem labelled (hn : 3 ≤ n) (hR : Regular n R) :
    ∃ r > 0, ∀ P, NGon n P → gap P R < r →
      Function.Injective (vertices n P R) ∧
      range (vertices n P R) = (aligned P R).pts.extremePoints ℝ ∧
      (optimal P R) '' P.pts = convexHull ℝ (range (vertices n P R)) := by
  have ht : ∃ r > 0, ∀ P, NGon n P → gap P R < r → Function.Injective (vertices n P R) := by
    by_contra! h
    choose K hK ht hbad using fun i => h (step i) (step_pos i)
    obtain ⟨i,hi⟩ := (eventually_injective hn hR hK (approaches_of_lt ht)).exists
    exact hbad i hi
  obtain ⟨r,hr,h⟩ := ht
  refine ⟨r,hr,fun P hp h' => ?_⟩
  have hi := h _ hp h'
  have ha : NGon n (aligned P R) := hp.place_body _
  have he : range (vertices n P R) = (aligned P R).pts.extremePoints ℝ := by
    refine eq_of_subset_of_ncard_le ?_ ?_ ha.1
    · rintro _ ⟨i,rfl⟩
      exact (vertices_spec hp R i).1
    · rw [ha.2,ncard_range_of_injective hi]
      simp
  exact ⟨hi,he,by rw [he,extreme_hull ha];rfl⟩

end OrbitMark
end Polygon
