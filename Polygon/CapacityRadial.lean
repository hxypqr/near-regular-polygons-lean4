import Polygon.CapacityFrames

/-! Canonical open-side coordinates and the radial folding map on the
reference regular polygon. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Filter Metric Tangential OrbitMark Real
open scoped Topology RealInnerProductSpace

variable {n : ℕ} {R : Body}

lemma unit (i : Fin n) : ‖Contact.normal n i‖ = 1 := ray_norm zero_le_one _

lemma left_vertex (hn : 3 ≤ n) (i : Fin n) :
    apothem n • Contact.normal n i + (-edge) • turn (Contact.normal n i) = vertex n i := by
  have hs : sin (π/n) ≠ 0 := by
    have h := (geom hn).2.2.1
    intro h'
    rw [h',mul_zero,inv_zero] at h
    exact lt_irrefl _ h
  have he := (endpoints (a := i.val*(2*π/n)+π/n) hs).1
  rw [add_sub_cancel_right] at he
  rw [vertex_expr]
  exact he

lemma normal_inj (hn : 3 ≤ n) : Function.Injective (Contact.normal n) := by
  intro i j he
  apply vertex_injective hn
  rw [← left_vertex hn,← left_vertex hn,he]

lemma turn_norm (v : Plane) : ‖turn v‖ = ‖v‖ := by
  have h : ‖turn v‖^2 = ‖v‖^2 := by
    simp [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,turn,sq_abs,add_comm]
  nlinarith [norm_nonneg v,norm_nonneg (turn v)]

lemma split_basis {u : Plane} (hu : ‖u‖ = 1) (p : Plane) :
    ⟪u,p⟫ • u + ⟪turn u,p⟫ • turn u = p := by
  have hs : (u 0)^2 + (u 1)^2 = 1 := by
    have h : ‖u‖^2 = 1 := by rw [hu,one_pow]
    simpa [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,sq_abs] using h
  ext i
  fin_cases i <;>
    simp [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two,turn]
  · linear_combination p 0 * hs
  · linear_combination p 1 * hs

lemma side_norm {u : Plane} (hu : ‖u‖ = 1) (a z : ℝ) :
    ‖a • u + z • turn u‖^2 = a^2 + z^2 := by
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,turn_orthogonal,
    norm_smul,norm_smul,turn_norm,hu,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_one,mul_one,sq_abs,sq_abs]
  ring

def radial (n : ℕ) (p : Plane) : ℝ := edge - √(‖p‖^2 - (apothem n)^2)

lemma radial_val (i : Fin n) (z : ℝ) :
    radial n (apothem n • Contact.normal n i + z • turn (Contact.normal n i)) =
      edge - |z| := by
  rw [radial,side_norm (unit _),add_sub_cancel_left,sqrt_sq_eq_abs]

lemma radial_cont (n : ℕ) : Continuous (radial n) := by unfold radial; fun_prop

lemma bound_face (hn : 3 ≤ n) (hR : Regular n R) {p : Plane} (hp : p ∈ R.pts)
    (i : Fin n) : ⟪Contact.normal n i,p⟫ ≤ apothem n := by
  rw [halfplanes hn hR] at hp
  rw [Contact.normal,Contact.ray_inner]
  exact hp _ (mem_range_self i)

lemma touches (hn : 3 ≤ n) (hR : Regular n R) {p : Plane} (hp : p ∈ frontier R.pts) :
    ∃ i : Fin n, ⟪Contact.normal n i,p⟫ = apothem n := by
  by_contra! h
  have h₀ := R.compact.isClosed.frontier_subset hp
  have h₁ : ∀ᶠ x in 𝓝 p, ∀ i : Fin n, ⟪Contact.normal n i,x⟫ ≤ apothem n := by
    apply eventually_all.mpr
    intro i
    have hlt := lt_of_le_of_ne (bound_face hn hR h₀ i) (h i)
    exact ((continuous_const.inner continuous_id).continuousAt.eventually
      (gt_mem_nhds hlt)).mono fun _ hx => le_of_lt hx
  apply hp.2
  rw [mem_interior_iff_mem_nhds,halfplanes hn hR]
  refine Filter.mem_of_superset h₁ ?_
  intro x hx t ht
  obtain ⟨i,rfl⟩ := ht
  rw [← Contact.ray_inner]
  exact hx i

lemma face_boundary (hn : 3 ≤ n) (hR : Regular n R) (i : Fin n) (z : ℝ) (hz : |z| ≤ edge) :
    apothem n • Contact.normal n i + z • turn (Contact.normal n i) ∈ frontier R.pts := by
  let u := Contact.normal n i
  let p := apothem n • u + z • turn u
  refine ⟨subset_closure (regular_span hn hR i z hz),?_⟩
  intro hin
  have hc : Continuous (fun t : ℝ => p + t • u) := by fun_prop
  have ha : p+(0:ℝ) • u ∈ interior R.pts := by simpa [p,u] using hin
  have ht := hc.continuousAt.eventually (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨t,ht,ht'⟩ := ((ht.filter_mono (nhdsWithin_le_nhds (s := Ioi 0))).and
    self_mem_nhdsWithin).exists
  have h := bound_face hn hR ht i
  change ⟪u,p+t • u⟫ ≤ _ at h
  rw [inner_add_right,show p = _ from rfl,inner_add_right,real_inner_smul_right,
    real_inner_smul_right,real_inner_smul_right,turn_orthogonal,real_inner_self_eq_norm_sq,
    show ‖u‖ = 1 from unit i] at h
  exact (not_le.mpr ht') (by linarith)

end Polygon.Capacity.Side
