import Polygon.OrbitFactorBody

/-! # Actual marked polygons near the reference

For each label, a closed disk centered at the opposite reference point
exposes that label and contains every other vertex strictly. This persists
for all small displacements. In particular the paths used below never
lose a vertex, and their vertex centroid is exactly zero. -/
noncomputable section
namespace Polygon.Sharp
open OrbitMark OrbitFactor Filter Topology Metric Set

variable {n : ℕ} {R : Body}

def verts (x : space n) (i : Fin n) := vertex n i + read i x

theorem verts_limit :
    Tendsto (verts (n:=n)) (𝓝 0) (𝓝 (vertex n)) := by
  refine tendsto_pi_nhds.mpr fun i => ?_
  simpa only [verts,map_zero,add_zero] using
    ((read i).continuous.tendsto 0).const_add (vertex n i)

theorem verts_sum (hn : 3 ≤ n) (x : space n) : ∑ i, verts x i = 0 := by
  simp only [verts, Finset.sum_add_distrib, vertex_sum hn, zero_add]
  exact x.property.1

theorem vertices_persist (hn : 3 ≤ n) :
    ∀ᶠ v in 𝓝 (vertex n), Function.Injective v ∧
      (convexHull ℝ (range v)).extremePoints ℝ = range v := by
  have he : ∀ᶠ v in 𝓝 (vertex n), ∀ i j, i ≠ j →
      dist (v j) (-vertex n i) < dist (v i) (-vertex n i) := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    have hp := sq_pos_of_pos (norm_sub_pos_iff.mpr ((vertex_injective hn).ne (Ne.symm h)))
    rw [norm_sub_sq_real,vertex_norm hn,vertex_norm hn] at hp
    have hl : dist (vertex n j) (-vertex n i) < dist (vertex n i) (-vertex n i) := by
      rw [dist_eq_norm,dist_eq_norm,sub_neg_eq_add,sub_neg_eq_add]
      apply lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _)
      rw [norm_add_sq_real,norm_add_sq_real,real_inner_self_eq_norm_sq,
        vertex_norm hn,vertex_norm hn]
      linarith
    let d (k : Fin n) := fun v : Fin n → Plane => dist (v k) (-vertex n i)
    have hd (k) : ContinuousAt (d k) (vertex n) :=
      ((continuous_apply k (A := fun _ : Fin n => Plane)).dist continuous_const).continuousAt
    exact ((hd j).eventually_lt (hd i) hl).mono fun _ h' _ => h'
  filter_upwards [he] with v hv
  refine ⟨fun i j hij => by
    by_contra h
    exact (hv i j h).ne (congrArg (dist · (-vertex n i)) hij.symm),
    Subset.antisymm extremePoints_convexHull_subset ?_⟩
  rintro _ ⟨i,rfl⟩
  let r := dist (v i) (-vertex n i)
  have hr : 0 < r := by
    letI : Nontrivial (Fin n) := ⟨⟨⟨0,by omega⟩, ⟨1,by omega⟩, by simp⟩⟩
    obtain ⟨j,hj⟩ := exists_ne i
    exact dist_nonneg.trans_lt (hv i j hj.symm)
  have sub : range v ⊆ closedBall (-vertex n i) r := by
    rintro _ ⟨j,rfl⟩
    by_cases h : i = j
    · subst j; exact mem_closedBall.mpr le_rfl
    exact mem_closedBall.mpr (hv i j h).le
  exact inter_extremePoints_subset_extremePoints_of_subset
    (convexHull_min sub (convex_closedBall _ _))
    ⟨subset_convexHull ℝ _ (mem_range_self i),
      StrictConvexSpace.sphere_subset_extremePoints_closedBall _ hr.ne' (mem_sphere.mpr rfl)⟩

variable [NeZero n]

set_option maxHeartbeats 600000 in
theorem actual (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ᶠ x in 𝓝 (0 : space n), NGon n (body hn hR x) ∧
      range (verts x) = (body hn hR x).pts.extremePoints ℝ ∧
      gap (body hn hR x) R ≤ ‖x‖ := by
  filter_upwards [body_actual hn hR, verts_limit.eventually (vertices_persist hn)] with x hx hv
  change (body hn hR x).pts = convexHull ℝ (range (verts x)) at hx
  refine ⟨?_, by rw [hx,hv.2], ?_⟩
  · rw [NGon,hx,hv.2,ncard_range_of_injective hv.1]
    exact ⟨finite_range _,by simp⟩
  · refine (gap_le _ _ (IsometryEquiv.refl Plane)).trans ?_
    rw [show (IsometryEquiv.refl Plane : Plane → Plane) = id from rfl,
      image_id,hx,hR.2]
    apply Orbit.hull_distance _ _ (norm_nonneg _)
    intro i
    rw [verts,dist_eq_norm,add_sub_cancel_left]
    exact read_bound x i

omit [NeZero n] in
theorem ray_limit (x : space n) :
    Tendsto (fun s : ℝ => s • x) (𝓝[>] 0) (𝓝 0) := by
  simpa using (show Continuous (fun s : ℝ => s • x) by fun_prop).continuousWithinAt
    (x:=0) (s:=Ioi 0) |>.tendsto

end Polygon.Sharp
