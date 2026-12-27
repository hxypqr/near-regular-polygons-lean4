import Polygon.OrbitMark
import Polygon.FiniteCompact

/-! # Limits of registered polygons

A Hausdorff limit of n-gons with interior is the hull of at most n
points. The labels can collide in the limit. -/
noncomputable section
namespace Polygon
open Set Metric Filter Topology OrbitMark

variable {n : ℕ} {R : Body}

theorem NGon.enumerate {P : Body} (hP : NGon n P) :
    ∃ v : Fin n → Plane, convexHull ℝ (range v) = P.pts := by
  classical
  haveI := hP.1.fintype
  have hc : Fintype.card (P.pts.extremePoints ℝ) = n := by
    simpa only [Set.ncard, Set.encard_eq_coe_toFinset_card, ENat.toNat_coe, Set.toFinset_card] using hP.2
  let e := (Fintype.equivFinOfCardEq hc).symm
  refine ⟨fun i => (e i).val,?_⟩
  have hr : range (fun i => (e i).val) = P.pts.extremePoints ℝ := by
    ext x
    constructor
    · rintro ⟨i,rfl⟩
      exact (e i).property
    intro hx
    obtain ⟨i,hi⟩ := e.surjective ⟨x,hx⟩
    exact ⟨i,congrArg Subtype.val hi⟩
  rw [hr,extreme_hull hP]

theorem hull_limit [NeZero n] {K : ℕ → Body} (hK : ∀ j, NGon n (K j)) (hk : Approaches K R) :
    ∃ V : Finset Plane, V.card ≤ n ∧ convexHull ℝ (↑V : Set Plane) = R.pts := by
  classical
  choose v hv using fun j => ((hK j).place_body (optimal (K j) R)).enumerate
  change ∀ j, convexHull ℝ (range (v j)) = (aligned (K j) R).pts at hv
  obtain ⟨C,hC⟩ := R.compact.isBounded.subset_closedBall 0
  obtain ⟨B,hB⟩ := (show Tendsto (fun j => gap (K j) R) atTop (𝓝 0) from hk).bddAbove_range
  have hb (j) : v j ∈ closedBall (0 : Fin n → Plane) (B+C) := by
    rw [mem_closedBall,dist_zero_right]
    have hBj : gap (K j) R ≤ B := hB (mem_range_self j)
    obtain ⟨y,hy⟩ := R.nonempty
    have hc := mem_closedBall.mp (hC hy)
    refine (pi_norm_le_iff_of_nonneg (add_nonneg ((gap_nonneg _ _).trans hBj)
      (dist_nonneg.trans hc))).mpr ?_
    intro i
    have hi : v j i ∈ (aligned (K j) R).pts := by
      rw [← hv]
      exact subset_convexHull ℝ _ (mem_range_self i)
    obtain ⟨z,hz,he⟩ := R.compact.exists_infDist_eq_dist R.nonempty (v j i)
    have hz' := infDist_le_hausdorffDist_of_mem hi
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (aligned (K j) R).nonempty R.nonempty
      (aligned (K j) R).compact.isBounded R.compact.isBounded)
    rw [he] at hz'
    rw [optimal_dist] at hz'
    rw [← dist_zero_right]
    exact (dist_triangle _ z _).trans (add_le_add (hz'.trans hBj) (mem_closedBall.mp (hC hz)))
  obtain ⟨w,_,φ,hφ,hw⟩ := (isCompact_closedBall _ _).tendsto_subseq (x := v) hb
  have hu : hausdorffDist (convexHull ℝ (range w)) R.pts ≤ 0 := by
    have h₁ := tendsto_iff_dist_tendsto_zero.mp hw
    have h₂ := hk.comp hφ.tendsto_atTop
    have h := h₁.add h₂
    rw [add_zero] at h
    apply ge_of_tendsto h
    filter_upwards with i
    let A := aligned (K (φ i)) R
    have hf := (Set.finite_range w).isCompact_convexHull ℝ
    have hn := (Set.range_nonempty w).mono (subset_convexHull ℝ (range w))
    have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded hn A.nonempty
      hf.isBounded A.compact.isBounded
    refine (hausdorffDist_triangle fin).trans (add_le_add ?_ (optimal_dist _ _).le)
    change hausdorffDist _ (aligned (K (φ i)) R).pts ≤ dist (v (φ i)) w
    rw [← hv,dist_comm]
    exact hull_bound _ _ dist_nonneg (fun j => dist_le_pi_dist _ _ j)
  have hf := (Set.finite_range w).isCompact_convexHull ℝ
  have hn := (Set.range_nonempty w).mono (subset_convexHull ℝ (range w))
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded hn R.nonempty
    hf.isBounded R.compact.isBounded
  refine ⟨Finset.univ.image w,Finset.card_image_le.trans (by simp),?_⟩
  rw [Finset.coe_image,Finset.coe_univ,Set.image_univ]
  exact (hf.isClosed.hausdorffDist_zero_iff_eq R.compact.isClosed fin).mp
    (le_antisymm hu hausdorffDist_nonneg)

end Polygon
