import Polygon.OrbitMarkAction
import Polygon.Scaling

/-! # The spectral functions on the marked hull

For degenerate hulls outside the domain of the local argument we give
the map an invariant default. Near zero the hull always has interior,
so the construction uses the actual Dirichlet eigenvalues there.
-/

noncomputable section
namespace Polygon
namespace OrbitFactor
open Filter Topology Metric Set OrbitMark

theorem eigen_congr {P Q : Body} (h : Congruent P Q) : eigen P = eigen Q := by
  obtain ⟨e,he⟩ := h
  ext j
  have hf : e.symm '' Q.pts = P.pts := by rw [← he];simp [Set.image_image]
  have h₁ := scaled_inclusion P Q e 0 1 one_pos (by
    intro x hx
    simpa [he] using (mem_image_of_mem e hx : e x ∈ e '' P.pts)) j
  have h₂ := scaled_inclusion Q P e.symm 0 1 one_pos (by
    intro x hx
    simpa [hf] using (mem_image_of_mem e.symm hx : e.symm x ∈ e.symm '' Q.pts)) j
  simpa using le_antisymm (by simpa using h₂ : eigen P j ≤ eigen Q j) (by simpa using h₁)

theorem first_congr {P Q : Body} (h : Congruent P Q) (t : ℝ) (m : ℕ) :
    firstHeat P t m = firstHeat Q t m := by rw [firstHeat,firstHeat,eigen_congr h]

variable {n : ℕ} [NeZero n] {R : Body} (hn : 3 ≤ n) (hR : Regular n R)

open scoped Classical in
def body (x : space n) : Body :=
  if h : ∃ P : Body, P.pts = (marking hn hR).hull x then h.choose else R

theorem body_pts {x : space n} (h : ∃ P : Body, P.pts = (marking hn hR).hull x) :
    (body hn hR x).pts = (marking hn hR).hull x := by
  unfold body
  rw [dif_pos h]
  exact h.choose_spec

theorem body_congr (x : space n) (g : DihedralGroup n) :
    Congruent (body hn hR x) (body hn hR (action n g x)) := by
  obtain ⟨e,he⟩ := (marking hn hR).hull_action g x
  by_cases h : ∃ P : Body, P.pts = (marking hn hR).hull x
  · refine ⟨e,?_⟩
    rw [body_pts hn hR h,he,body_pts hn hR]
    exact ⟨place (body hn hR x) e,by change e '' _ = _;rw [body_pts hn hR h,he]⟩
  · have h' : ¬∃ P : Body, P.pts = (marking hn hR).hull (action n g x) := by
      rintro ⟨P,hP⟩
      refine h ⟨place P e.symm,?_⟩
      change e.symm '' P.pts = _
      rw [hP,← he]
      simp [image_image]
    unfold body
    rw [dif_neg h,dif_neg h']
    exact ⟨IsometryEquiv.refl Plane,Set.image_id _⟩

theorem body_realize {P : Body} (hp : NGon n P) (hr : gap P R < (marking hn hR).r) :
    Congruent P (body hn hR (mark hn R P)) := by
  obtain ⟨e,he⟩ := (marking hn hR).realize P hp hr
  exact ⟨e,he.trans (body_pts hn hR ⟨place P e,he⟩).symm⟩

private theorem inner_point {A B : Set Plane}
    (hA : IsCompact A) (hB : IsCompact B) (hne : B.Nonempty) (hc : Convex ℝ B)
    {r : ℝ} {y : Plane} (hr : 0 < r) (hd : hausdorffDist A B < r)
    (hb : closedBall y r ⊆ A) : y ∈ B := by
  by_contra h
  obtain ⟨L,u,sep,hu⟩ := geometric_hahn_banach_closed_point hc hB.isClosed h
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall (0 : Plane) r).exists_isMaxOn
    ⟨0,mem_closedBall_self hr.le⟩ L.continuous.continuousOn
  have hy : y + v ∈ closedBall y r := by simpa [mem_closedBall,dist_eq_norm] using hv
  have hf := hausdorffEDist_ne_top_of_nonempty_of_bounded ⟨_,hb hy⟩ hne
    hA.isBounded hB.isBounded
  obtain ⟨z,hz,hdz⟩ := exists_dist_lt_of_hausdorffDist_lt (hb hy) hd hf
  have hw : y + v - z ∈ closedBall (0 : Plane) r := by
    rw [mem_closedBall,dist_zero_right,← dist_eq_norm]
    exact hdz.le
  have upper : L (y+v-z) ≤ L v := hm hw
  rw [map_sub,map_add] at upper
  linarith [sep z hz]

include hR in
theorem hull_near {V G : Type} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ρ : G →* (V →ₗ[ℝ] V)} (A : Orbit.Marking n R ρ) :
    ∀ᶠ x in 𝓝 (0:V), ∃ P : Body, P.pts = A.hull x := by
  obtain ⟨c,hc⟩ := R.inside
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  have he : A.hull 0 = R.pts := by
    rw [hR.2,Orbit.Marking.hull]
    have hz : A.vertices 0 = vertex n := by
      funext i
      rw [Orbit.Marking.vertices,map_zero,add_zero]
    rw [hz]
  have ht : Tendsto (fun x : V => A.bound * ‖(0:V) - x‖) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : V => A.bound * ‖(0:V) - x‖)
      by fun_prop).tendsto 0
  have hp := half_pos hr
  filter_upwards [ht.eventually (gt_mem_nhds hp)] with x hx
  have hd := (A.hull_bound 0 x).trans_lt hx
  rw [he] at hd
  have hv : IsCompact (A.hull x) := (finite_range _).isCompact_convexHull ℝ
  have hu : Convex ℝ (A.hull x) := convex_convexHull ℝ _
  have hs : ball c (r/2) ⊆ A.hull x := by
    intro y hy
    refine inner_point R.compact hv
      ⟨_,subset_convexHull ℝ _ (mem_range_self (f:=A.vertices x) 0)⟩ hu hp hd ?_
    intro z hz
    apply hb
    exact mem_closedBall.mpr ((dist_triangle z y c).trans (by
      linarith [mem_closedBall.mp hz,mem_ball.mp hy]))
  exact ⟨⟨_,hv,hu,c,mem_interior_iff_mem_nhds.mpr
    (mem_of_superset (ball_mem_nhds _ hp) hs)⟩,rfl⟩

theorem body_actual : ∀ᶠ x in 𝓝 (0 : space n),
    (body hn hR x).pts = (marking hn hR).hull x :=
  (hull_near hR (marking hn hR)).mono fun _ h => body_pts hn hR h

omit [NeZero n] in
include hR in
theorem close_mark {q : space n → Prop} (h : ∀ᶠ x in 𝓝 (0 : space n), q x) :
    ∃ r > 0, ∀ P, NGon n P → gap P R < r → q (mark hn R P) := by
  by_contra! hf
  choose P hP hr hbad using fun i => hf (step i) (step_pos i)
  obtain ⟨i,hi⟩ := ((mark_limit hn hR hP (approaches_of_lt hr)).eventually h).exists
  exact hbad i hi

end OrbitFactor
end Polygon
