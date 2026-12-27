import Polygon.StrictRadial
import Polygon.StrictNonneg

/-! A weak maximum principle and strict domain monotonicity, without
analytic regularity or any external PDE input. -/

noncomputable section
namespace Polygon.Strict
open MeasureTheory Set Filter Metric
open scoped Topology

variable {K : Body} {z : Pair} {c : Plane} {r R : ℝ}

/-- A nonnegative weak eigenfunction which is zero on a ball is zero
on every larger concentric ball compactly contained in the domain. -/
lemma propagate (hz : z ∈ H0 K) (hp : ∀ᵐ x ∂volume, 0 ≤ z.1 x)
    (hw : Weak K z (eigen K 0)) (hr : 0 < r)
    (hzero : ∀ᵐ x ∂volume, x ∈ ball c r → z.1 x = 0)
    (hR : 0 < R) (hball : closedBall c R ⊆ interior K.pts) :
    ∀ᵐ x ∂volume, x ∈ ball c R → z.1 x = 0 := by
  obtain ⟨v,hv,hs,hv₀,hoff,hpos⟩ := barrier c hR hr
  have hmem : pair hv ∈ H0 K :=
    (tests K).le_topologicalClosure ⟨_,hv,hs.trans hball,rfl⟩
  have hq := hw _ hmem
  rw [green hz hv] at hq
  have hv' : 0 ≤ inner ℝ z.1 (pair hv).1 := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [hp,(scalar_mem hv).coeFn_toLp] with x hx hx'
    change 0 ≤ inner ℝ (z.1 x) ((scalar_mem hv).toLp v x)
    rw [hx',Real.inner_apply]
    exact mul_nonneg hx (hv₀ _)
  let u := (pair (lap_smooth hv)).1
  have hnn : 0 ≤ᵐ[volume] (fun x => inner ℝ (z.1 x) (u x)) := by
    filter_upwards [hp,hzero,(scalar_mem (lap_smooth hv)).coeFn_toLp] with x hx hx' he
    change 0 ≤ inner ℝ (z.1 x) ((scalar_mem (lap_smooth hv)).toLp _ x)
    rw [he,Real.inner_apply]
    by_cases hi : x ∈ ball c r
    · simp [hx' hi]
    by_cases hi' : x ∈ ball c R
    · exact mul_nonneg hx (hpos x hi' hi).le
    simp [hoff x hi']
  have hu : inner ℝ z.1 u ≤ 0 :=
    neg_nonneg.mp (hq.symm ▸ mul_nonneg (eigen_nonneg K 0) hv')
  rw [L2.inner_def] at hu
  have heq := (integral_eq_zero_iff_of_nonneg_ae hnn (L2.integrable_inner z.1 u)).mp
    (le_antisymm hu (integral_nonneg_of_ae hnn))
  filter_upwards [heq,hzero,(scalar_mem (lap_smooth hv)).coeFn_toLp] with x hx hx' he hi
  change inner ℝ (z.1 x) ((scalar_mem (lap_smooth hv)).toLp _ x) = 0 at hx
  rw [he,Real.inner_apply] at hx
  by_cases hi' : x ∈ ball c r
  · exact hx' hi'
  exact (mul_eq_zero.mp hx).resolve_right (hpos x hi hi').ne'

/-- Connectedness propagates local vanishing throughout the interior. -/
lemma zero_everywhere (hz : z ∈ H0 K) (hp : ∀ᵐ x ∂volume, 0 ≤ z.1 x)
    (hw : Weak K z (eigen K 0)) (hr : 0 < r) (hc : c ∈ interior K.pts)
    (hzero : ∀ᵐ x ∂volume, x ∈ ball c r → z.1 x = 0) : z.1 = 0 := by
  let S := {A : Set Plane | IsOpen A ∧ ∀ᵐ x ∂volume, x ∈ A → z.1 x = 0}
  let Z := ⋃₀ S
  have ho : IsOpen Z := isOpen_sUnion fun _ h => h.1
  have hcZ : c ∈ Z := mem_sUnion.mpr ⟨ball c r,⟨isOpen_ball,hzero⟩,mem_ball_self hr⟩
  have hcl : interior K.pts ⊆ Z ∪ (closure Z)ᶜ := by
    intro x hx
    by_cases hx' : x ∈ closure Z
    · left
      obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
      obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx' (d/2) (by positivity)
      obtain ⟨A,hA,hyA⟩ := mem_sUnion.mp hy
      obtain ⟨t,ht,htA⟩ := Metric.isOpen_iff.mp hA.1 y hyA
      have hb : closedBall y (d/2) ⊆ interior K.pts :=
        (closedBall_subset_ball' (by rw [dist_comm]; linarith)).trans hs
      have hlocal : ∀ᵐ w ∂volume, w ∈ ball y t → z.1 w = 0 := by
        filter_upwards [hA.2] with w hw' hw''
        exact hw' (htA hw'')
      have hwide := propagate hz hp hw ht hlocal (by positivity) hb
      exact mem_sUnion.mpr ⟨ball y (d/2),⟨isOpen_ball,hwide⟩,mem_ball.mpr hxy⟩
    exact Or.inr hx'
  have hZ : interior K.pts ⊆ Z :=
    K.convex.interior.isPreconnected.subset_left_of_subset_union ho
      isClosed_closure.isOpen_compl
      (Set.disjoint_left.mpr fun _ h h' => h' (subset_closure h)) hcl ⟨c,hc,hcZ⟩
  obtain ⟨T,hcT,hTS,hTU⟩ :=
    TopologicalSpace.isOpen_sUnion_countable S (fun _ h => h.1)
  have hT : ∀ᵐ x ∂volume, ∀ A ∈ T, x ∈ A → z.1 x = 0 :=
    (ae_ball_iff hcT).mpr fun A hA => (hTS hA).2
  apply Lp.ext
  refine Filter.EventuallyEq.trans ?_ (Lp.coeFn_zero ℝ 2 volume).symm
  filter_upwards [hT,vanish hz] with x hx hx'
  by_cases hi : x ∈ interior K.pts
  · have hxT : x ∈ ⋃₀ T := by rw [hTU]; exact hZ hi
    obtain ⟨A,hA,hxA⟩ := mem_sUnion.mp hxT
    exact hx A hA hxA
  exact hx' hi

end Polygon.Strict

namespace Polygon

/-- Strict domain monotonicity for the first variational Dirichlet
eigenvalue of planar convex bodies. -/
theorem strict_unconditional {P K : Body} (h : P.pts ⊆ K.pts)
    (he : eigen K 0 = eigen P 0) : K.pts = P.pts := by
  by_contra hne
  obtain ⟨x,r,hr,hs⟩ := Strict.gap_ball h hne
  obtain ⟨z,hz,hn,hq,hp⟩ := Strict.nonnegative_minimizer P
  have hz' := Strict.extend h hz
  have hw : Strict.Weak K z (eigen K 0) :=
    Strict.weak_of_equality hz' (by rw [hn,hq,he]; ring)
  have h0 : z.1 = 0 := by
    apply Strict.zero_everywhere hz' hp hw hr (hs (Metric.mem_ball_self hr)).1
    filter_upwards [Strict.vanish hz] with y hy hmem
    exact hy (fun hi => (hs hmem).2 (interior_subset hi))
  rw [h0,norm_zero] at hn
  exact zero_ne_one hn

end Polygon
