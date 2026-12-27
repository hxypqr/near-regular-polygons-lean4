import Polygon.OrbitMark

/-! # Matching the vertices of nearby polygons

A regular vertex has a uniform exposing cone. The same cone with slightly
smaller opening works on a neighbourhood of the regular list. Choosing
support maximizers on a competitor therefore gives linear control of
individual vertex errors, including the displacement of the centroid. -/
noncomputable section
namespace Polygon.Sharp
open Filter Topology Metric Set OrbitMark

variable {n : ℕ}

private lemma exposing (hn : 3 ≤ n) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ v in 𝓝 (vertex n), ∀ i j : Fin n, i ≠ j →
      c < dist (v i) (v j) ∧
      c * dist (v j) (v i) < inner ℝ (vertex n i) (v i - v j) := by
  have hh : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ i j : Fin n, i ≠ j →
      c < dist (vertex n i) (vertex n j) ∧
      c * dist (vertex n j) (vertex n i) <
        inner ℝ (vertex n i) (vertex n i - vertex n j) := by
    refine eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))
    by_cases hij : i = j
    · simp [hij]
    have hd := dist_pos.mpr ((vertex_injective hn).ne hij)
    have he : 0 < inner ℝ (vertex n i) (vertex n i - vertex n j) := by
      have h := sq_pos_of_pos hd
      rw [dist_eq_norm,norm_sub_sq_real,vertex_norm hn,vertex_norm hn] at h
      rw [inner_sub_right,real_inner_self_eq_norm_sq,vertex_norm hn]
      linarith
    have ht : Tendsto (fun c => c * dist (vertex n j) (vertex n i))
        (𝓝[>] (0:ℝ)) (𝓝 0) := by
      have hid : Tendsto (fun t => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa only [zero_mul] using hid.mul_const (dist (vertex n j) (vertex n i))
    filter_upwards [(eventually_lt_nhds hd).filter_mono nhdsWithin_le_nhds,
      ht.eventually (eventually_lt_nhds he)] with c hc hc'
    exact fun _ => ⟨hc,hc'⟩
  obtain ⟨c,hc,h⟩ := (hh.and self_mem_nhdsWithin).exists
  refine ⟨c,h,eventually_all.mpr (fun i => eventually_all.mpr (fun j => ?_))⟩
  by_cases hij : i = j
  · simp [hij]
  obtain ⟨hd,he⟩ := hc i j hij
  have hi := (continuous_apply i (A := fun _ : Fin n => Plane)).tendsto (vertex n)
  have hj := (continuous_apply j (A := fun _ : Fin n => Plane)).tendsto (vertex n)
  filter_upwards [(hi.dist hj).eventually (lt_mem_nhds hd),
    ((hj.dist hi).const_mul c).eventually_lt
      ((tendsto_const_nhds (x := vertex n i)).inner (hi.sub hj)) he] with v hv hv'
  exact fun _ => ⟨hv,hv'⟩

private lemma cone_convex {c : ℝ} (hc : 0 ≤ c) (p x : Plane) :
    Convex ℝ {y : Plane | c * dist y p ≤ inner ℝ x (p - y)} := by
  intro y hy z hz a b ha hb hab
  have h := (convexOn_univ_dist p).2 (mem_univ y) (mem_univ z) ha hb hab
  change dist (a • y + b • z) p ≤ a * dist y p + b * dist z p at h
  change c * dist (a • y + b • z) p ≤ inner ℝ x (p - (a • y + b • z))
  refine (mul_le_mul_of_nonneg_left h hc).trans ?_
  rw [show p - (a • y + b • z) = a • (p-y) + b • (p-z) by
    rw [smul_sub,smul_sub,sub_add_sub_comm,← add_smul,hab,one_smul],
    inner_add_right,real_inner_smul_right,real_inner_smul_right,mul_add,
    mul_left_comm c a,mul_left_comm c b]
  exact add_le_add (mul_le_mul_of_nonneg_left hy ha) (mul_le_mul_of_nonneg_left hz hb)

private lemma nearby (P Q : Body) {x : Plane} (hx : x ∈ P.pts) :
    ∃ y ∈ Q.pts, dist x y ≤ hausdorffDist P.pts Q.pts := by
  obtain ⟨y,hy,he⟩ := Q.compact.exists_infDist_eq_dist Q.nonempty x
  refine ⟨y,hy,?_⟩
  rw [← he]
  exact infDist_le_hausdorffDist_of_mem hx
    (hausdorffEDist_ne_top_of_nonempty_of_bounded P.nonempty Q.nonempty
      P.compact.isBounded Q.compact.isBounded)

private lemma support_estimate {P Q : Body} {p x w : Plane} {c : ℝ} (hc : 0 < c)
    (hp : p ∈ P.pts) (hw : w ∈ Q.pts)
    (he : ∀ y ∈ P.pts, c * dist y p ≤ inner ℝ x (p - y))
    (hm : ∀ z ∈ Q.pts, inner ℝ x z ≤ inner ℝ x w) :
    dist w p ≤ (1 + 2 * ‖x‖ / c) * hausdorffDist Q.pts P.pts := by
  obtain ⟨z,hz,hz'⟩ := nearby P Q hp
  obtain ⟨y,hy,hy'⟩ := nearby Q P hw
  rw [hausdorffDist_comm] at hz'
  have h₁ := (norm_inner_le_norm (𝕜 := ℝ) x (p-z)).trans
    (mul_le_mul_of_nonneg_left (dist_eq_norm p z ▸ hz') (norm_nonneg _))
  have h₂ := (norm_inner_le_norm (𝕜 := ℝ) x (w-y)).trans
    (mul_le_mul_of_nonneg_left (dist_eq_norm w y ▸ hy') (norm_nonneg _))
  rw [Real.norm_eq_abs,inner_sub_right] at h₁ h₂
  have h₃ := he y hy
  rw [inner_sub_right] at h₃
  refine (dist_triangle w y p).trans ?_
  rw [add_mul,one_mul,div_mul_eq_mul_div]
  refine add_le_add hy' ((le_div_iff₀ hc).mpr ?_)
  linarith [hm _ hz, le_trans (le_abs_self _) h₁, le_trans (le_abs_self _) h₂]

/-- For any nearby first list, one can label the optimally registered
competitor with a uniform Lipschitz bound, without a prior choice of labels. -/
theorem match_vertices (hn : 3 ≤ n) :
    ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ᶠ v in 𝓝 (vertex n),
      ∀ P Q : Body, NGon n P → NGon n Q → range v = P.pts.extremePoints ℝ →
        gap Q P < δ → ∃ w : Fin n → Plane, Function.Injective w ∧
          range w = (aligned Q P).pts.extremePoints ℝ ∧
          ∀ i, dist (w i) (v i) ≤ C * gap Q P := by
  obtain ⟨c,hc,hv⟩ := exposing hn
  let C := 1 + 2 * radius n / c
  have hC : 0 < C := by
    have := radius_pos hn
    unfold C
    positivity
  refine ⟨C,c / (2*C),hC,by positivity,?_⟩
  filter_upwards [hv] with v h P Q hp hq he hg
  have ha : NGon n (aligned Q P) := hq.place_body _
  let w := OrbitMark.vertices n Q P
  have hd (i : Fin n) : dist (w i) (v i) ≤ C * gap Q P := by
    have hx : v i ∈ P.pts := extremePoints_subset (he ▸ mem_range_self i)
    obtain ⟨hw,hm⟩ := vertices_spec hq P i
    have hr : P.pts ⊆ {y : Plane | c * dist y (v i) ≤ inner ℝ (vertex n i) (v i - y)} := by
      rw [← extreme_hull hp,← he]
      refine convexHull_min ?_ (cone_convex hc.le _ _)
      rintro _ ⟨j,rfl⟩
      by_cases hij : i = j
      · simp [hij]
      exact (h i j hij).2.le
    have ht := support_estimate hc hx (extremePoints_subset hw) (fun _ hy => hr hy) hm
    rw [vertex_norm hn,optimal_dist] at ht
    exact ht
  have hi : Function.Injective w := by
    intro i j hij
    by_contra hne
    have h₁ := (h i j hne).1
    have h₂ := hd i
    rw [hij,dist_comm] at h₂
    have h₃ := (lt_div_iff₀ (show 0 < 2*C by positivity)).mp hg
    linarith only [dist_triangle (v i) (w j) (v j),h₁,h₂,h₃,hd j]
  refine ⟨w,hi,eq_of_subset_of_ncard_le ?_ ?_ ha.1,hd⟩
  · rintro _ ⟨i,rfl⟩
    exact (vertices_spec hq P i).1
  rw [ha.2,ncard_range_of_injective hi]
  simp

private lemma centroid_estimate (hn : 3 ≤ n) (e : Plane ≃ᵢ Plane)
    (u v w : Fin n → Plane) (hu : ∑ i, u i = 0) (hv : ∑ i, v i = 0)
    (hi : Function.Injective w) (hw : range w = e '' range u)
    {r : ℝ} (hd : ∀ i, dist (w i) (v i) ≤ r) :
    ∀ i, ∃ j, ‖v i‖ ≤ ‖u j‖ + 2 * r := by
  have ht (i) : ∃ j, e (u j) = w i := by
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := (show w i ∈ e '' range u from hw ▸ mem_range_self (f := w) i)
    exact ⟨j,hj⟩
  choose f hf using ht
  have hf' : Function.Injective f := by
    intro i j h
    apply hi
    rw [← hf i,← hf j,h]
  let a := Equiv.ofBijective f (⟨hf', Finite.surjective_of_injective hf'⟩)
  have hs : ∑ i, (w i - v i) = (n:ℝ) • e 0 := by
    rw [Finset.sum_sub_distrib,hv,sub_zero]
    have he : w = fun i => e (u (a i)) := funext fun i => (hf i).symm
    rw [he,Equiv.sum_comp a (fun i => e (u i))]
    simp only [Registration.decompose e (u _),Finset.sum_add_distrib,← map_sum,hu,
      map_zero,zero_add,Finset.sum_const,Finset.card_univ,Fintype.card_fin,Nat.cast_smul_eq_nsmul]
  have h₀ : ‖e 0‖ ≤ r := by
    have h := (norm_sum_le Finset.univ (fun i => w i - v i)).trans
      (Finset.sum_le_card_nsmul _ _ r (fun i _ => by rw [← dist_eq_norm]; exact hd i))
    rw [hs,norm_smul,Real.norm_of_nonneg (by positivity),Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul] at h
    exact le_of_mul_le_mul_left h (by positivity)
  intro i
  refine ⟨f i,?_⟩
  have h₁ := dist_triangle (w i) (e 0) 0
  rw [← hf i,e.dist_eq,dist_zero_right,dist_zero_right,dist_zero_right] at h₁
  have h₂ := dist_triangle (v i) (w i) 0
  rw [dist_zero_right,dist_zero_right,dist_comm (v i)] at h₂
  rw [hf i] at h₁
  linarith [hd i,h₀]

private lemma reverse_gap (P Q : Body) : gap Q P ≤ gap P Q := by
  obtain ⟨e,he⟩ := gap_attained P Q
  refine (gap_le Q P e.symm).trans ?_
  rw [← hausdorffDist_image e.isometry,Set.image_image,hausdorffDist_comm,← he]
  simp

/-- The largest radius measured from the vertex centroid is Lipschitz
at nearby polygons, even after taking the infimum over rigid motions. -/
theorem radial_bound (hn : 3 ≤ n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ v in 𝓝 (vertex n), ∀ (u : Fin n → Plane) (P Q : Body),
      NGon n P → NGon n Q → range v = P.pts.extremePoints ℝ →
      range u = Q.pts.extremePoints ℝ → (∑ i, v i) = 0 → (∑ i, u i) = 0 →
      ∀ i, ∃ j, ‖v i‖ ≤ ‖u j‖ + C * gap P Q := by
  obtain ⟨C,δ,hC,hδ,h⟩ := match_vertices hn
  let B := max (2*C) ((radius n + 1)/δ)
  have hb : 2*C ≤ B := le_max_left _ _
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb
  have hv' : ∀ᶠ v in 𝓝 (vertex n), ∀ i, ‖v i‖ < radius n + 1 := by
    refine eventually_all.mpr (fun i => ?_)
    exact ((continuous_apply i (A := fun _ : Fin n => Plane)).tendsto
      (vertex n)).norm.eventually (eventually_lt_nhds (by rw [vertex_norm hn]; linarith))
  refine ⟨B,hB,?_⟩
  filter_upwards [h,hv'] with v hm hv u P Q hp hq he he' h₁ h₂ i
  by_cases hg : gap Q P < δ
  · obtain ⟨w,hi,hw,hd⟩ := hm P Q hp hq he hg
    rw [aligned,place_extreme,← he'] at hw
    obtain ⟨j,hj⟩ := centroid_estimate hn _ u v w h₂ h₁ hi hw hd i
    refine ⟨j,hj.trans (add_le_add le_rfl ?_)⟩
    rw [← mul_assoc]
    exact mul_le_mul hb (reverse_gap P Q) (gap_nonneg Q P) hB.le
  · refine ⟨i,(hv i).le.trans (le_add_of_nonneg_of_le (norm_nonneg _) ?_)⟩
    exact ((div_le_iff₀ hδ).mp (le_max_right (2*C) ((radius n + 1)/δ))).trans
      (mul_le_mul_of_nonneg_left ((le_of_not_gt hg).trans (reverse_gap P Q)) hB.le)

end Polygon.Sharp
