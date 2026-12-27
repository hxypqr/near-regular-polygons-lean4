import Polygon.Tangential

/-! Existence of the reference body at every order at least three.
In particular, the definition by extreme points agrees with the vertex list. -/
noncomputable section
namespace Polygon
open Tangential Real Set Metric Filter Topology

variable {n : ℕ}

lemma ray_norm {r : ℝ} (hr : 0 ≤ r) (t : ℝ) : ‖ray r t‖ = r := by
  have h : ‖ray r t‖^2 = r^2 := by
    simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,ray,sq_abs]
    linear_combination r^2 * sin_sq_add_cos_sq t
  nlinarith [norm_nonneg (ray r t)]

theorem vertex_injective (hn : 3 ≤ n) : Function.Injective (vertex n) := by
  obtain ⟨hd,hd',hr,_⟩ := geom hn
  intro i j h
  rw [vertex_expr,vertex_expr] at h
  have he := congrArg (face (i.val*(2*π/n))) h
  rw [eval,eval,sub_self,cos_zero,mul_one] at he
  have hc := (mul_left_cancel₀ hr.ne' ((mul_one _).trans he)).symm
  obtain ⟨z,hz⟩ := (cos_eq_one_iff _).mp hc
  rw [show 2*π/n = 2*(π/n) by ring] at hz
  have h₁ : (i.val:ℝ) * (π/n) < π :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt : (i.val:ℝ)<n) hd).trans_eq hd'
  have h₂ : (j.val:ℝ) * (π/n) < π :=
    (mul_lt_mul_of_pos_right (by exact_mod_cast j.isLt : (j.val:ℝ)<n) hd).trans_eq hd'
  have hz0 : z = 0 := by
    rcases lt_trichotomy z 0 with h|h|h
    · have hz' : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      nlinarith [show 0 ≤ (i.val:ℝ)*(π/n) by positivity, Real.pi_pos]
    · exact h
    · have hz' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith [show 0 ≤ (j.val:ℝ)*(π/n) by positivity, Real.pi_pos]
  rw [hz0, Int.cast_zero,zero_mul] at hz
  have hv := mul_right_cancel₀ (by positivity : (2*(π/n)) ≠ 0) (sub_eq_zero.mp hz.symm)
  exact Fin.ext (by exact_mod_cast hv)

lemma vertices_extreme (hn : 3 ≤ n) :
    (convexHull ℝ (range (vertex n))).extremePoints ℝ = range (vertex n) := by
  let r := (2*sin (π/n))⁻¹
  have hr : 0 < r := (geom hn).2.2.1
  have hm : range (vertex n) ⊆ sphere (0:Plane) r := by
    rintro _ ⟨i,rfl⟩
    rw [mem_sphere,dist_zero_right,vertex_expr]
    exact ray_norm hr.le _
  have hh := convexHull_min (hm.trans sphere_subset_closedBall) (convex_closedBall _ _)
  refine Set.Subset.antisymm extremePoints_convexHull_subset ?_
  intro x hx
  exact inter_extremePoints_subset_extremePoints_of_subset hh
    ⟨subset_convexHull ℝ _ hx, StrictConvexSpace.sphere_subset_extremePoints_closedBall
      (0:Plane) hr.ne' (hm hx)⟩

theorem exists_regular (hn : 3 ≤ n) : ∃ R, Regular n R := by
  let S := convexHull ℝ (range (vertex n))
  obtain ⟨hd,hd',hr,ha⟩ := geom hn
  have hc : IsCompact S := (finite_range (vertex n)).isCompact_convexHull ℝ
  have hv : Convex ℝ S := convex_convexHull ℝ _
  have hin : (0:Plane) ∈ interior S := by
    rw [mem_interior_iff_mem_nhds]
    have h : ∀ᶠ x in nhds (0:Plane), ∀ i : Fin n,
        face (i.val * (2*(π/n)) + π/n) x ≤ apothem n := by
      apply eventually_all.mpr
      intro i
      let F := face (i.val * (2*(π/n)) + π/n)
      have h0 : F 0 < apothem n := by rw [map_zero]; exact ha
      exact (F.continuous_of_finiteDimensional.continuousAt.eventually
        (gt_mem_nhds h0)).mono fun _ hx => le_of_lt hx
    exact Filter.mem_of_superset h fun x hx => inside hn hd hd' hr hx hv hc.isClosed (by
      intro i
      rw [show 2*(π/n) = 2*π/n by ring,← vertex_expr i]
      exact subset_convexHull ℝ _ ⟨i,rfl⟩)
  refine ⟨⟨S,hc,hv,0,hin⟩,?_,rfl⟩
  change (S.extremePoints ℝ).Finite ∧ (S.extremePoints ℝ).ncard = n
  unfold S
  rw [vertices_extreme hn,ncard_range_of_injective (vertex_injective hn)]
  exact ⟨finite_range _,by simp⟩
end Polygon
