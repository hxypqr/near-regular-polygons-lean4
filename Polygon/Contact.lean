import Polygon.Reference
import Polygon.Sandwich

/-! Radial contacts and quantitative control of the supporting normals in §8.
No smoothness of the approximating body is assumed. -/
noncomputable section
namespace Polygon.Contact
open Set Metric Filter Topology Real Tangential
open scoped RealInnerProductSpace

theorem supporting {K : Body} {z : Plane} (hz : z ∉ interior K.pts) :
    ∃ v : Plane, ‖v‖ = 1 ∧ ∀ x ∈ K.pts, ⟪v,x⟫ ≤ ⟪v,z⟫ := by
  obtain ⟨L,h⟩ := geometric_hahn_banach_open_point K.convex.interior isOpen_interior hz
  have hL : L ≠ 0 := by
    obtain ⟨x,hx⟩ := K.inside
    intro he
    simpa [he] using h x hx
  have hs : K.pts ⊆ {x | L x ≤ L z} := by
    apply (subset_closure (s := K.pts)).trans
    rw [← K.convex.closure_interior_eq_closure_of_nonempty_interior K.inside]
    exact closure_minimal (fun x hx => (h x hx).le)
      (isClosed_le L.continuous continuous_const)
  let w := (InnerProductSpace.toDual ℝ Plane).symm L
  have hw : ‖w‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ _
  have hp := norm_pos_iff.mpr hL
  refine ⟨‖L‖⁻¹ • w, ?_, fun x hx => ?_⟩
  · rw [norm_smul, hw, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hp.ne']
  · rw [real_inner_smul_left,real_inner_smul_left]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simpa only [w, ← InnerProductSpace.toDual_apply_apply,
      LinearIsometryEquiv.apply_symm_apply] using (show L x ≤ L z from hs hx)

lemma disk {R K : Body} {a ε : ℝ}
    (hd : hausdorffDist K.pts R.pts < ε) (hb : closedBall (0 : Plane) a ⊆ R.pts) :
    closedBall (0 : Plane) (a-ε) ⊆ K.pts := by
  have hp := hausdorffDist_nonneg.trans_lt hd
  have h : (IsometryEquiv.refl Plane) '' R.pts = R.pts := Set.image_id _
  intro y hy
  apply Selection.inner (P := R) (e := IsometryEquiv.refl Plane) hp
  · rw [h, hausdorffDist_comm]
    exact hd
  · rw [h]
    intro x hx
    apply hb
    apply mem_closedBall.mpr
    exact (dist_triangle x y 0).trans (by linarith [mem_closedBall.mp hx,mem_closedBall.mp hy])

structure Data (K : Body) (u : Plane) (a ε : ℝ) where
  radius : ℝ
  normal : Plane
  contact : radius • u ∈ K.pts
  max : ∀ s : ℝ, s • u ∈ K.pts → s ≤ radius
  unit : ‖normal‖ = 1
  support : ∀ x ∈ K.pts, ⟪normal,x⟫ ≤ ⟪normal,radius • u⟫
  radial : |radius-a| ≤ ε
  deviation : a * ‖normal-u‖ ^ 2 ≤ 4*ε

lemma bound (u x : Plane) (hu : ‖u‖ = 1) : ⟪u,x⟫ ≤ ‖x‖ := by
  have h := norm_inner_le_norm (𝕜 := ℝ) u x
  rw [hu,one_mul,Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

theorem construct {R K : Body} {a ε : ℝ} {u : Plane} (ha : ε < a)
    (hd : hausdorffDist K.pts R.pts < ε) (hb : closedBall (0 : Plane) a ⊆ R.pts)
    (hu : ‖u‖ = 1) (hf : ∀ x ∈ R.pts, ⟪u,x⟫ ≤ a) : Nonempty (Data K u a ε) := by
  have hp := hausdorffDist_nonneg.trans_lt hd
  have hi := disk hd hb
  have hin (w : Plane) (hw : ‖w‖ = 1) : (a-ε) • w ∈ K.pts := by
    apply hi
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha.le),
      hw,mul_one]
  have hout (s : ℝ) (hs : s • u ∈ K.pts) : s ≤ a+ε := by
    obtain ⟨y,hy,hy'⟩ := exists_dist_lt_of_hausdorffDist_lt hs hd
      (hausdorffEDist_ne_top_of_nonempty_of_bounded K.nonempty R.nonempty
        K.compact.isBounded R.compact.isBounded)
    rw [dist_eq_norm] at hy'
    have h := (bound u (s • u - y) hu).trans_lt hy'
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq,hu] at h
    linarith [hf y hy]
  let I := Icc (a-ε) (a+ε) ∩ (fun t : ℝ => t • u) ⁻¹' K.pts
  have hc : IsCompact I := isCompact_Icc.inter_right
    (K.compact.isClosed.preimage (continuous_id.smul continuous_const))
  have hn : a-ε ∈ I := ⟨⟨le_rfl,by linarith⟩,hin u hu⟩
  obtain ⟨r,⟨⟨hr,hr'⟩,hz⟩,hm⟩ := hc.exists_isMaxOn ⟨_,hn⟩ continuous_id.continuousOn
  have hmax (s : ℝ) (hs : s • u ∈ K.pts) : s ≤ r := by
    rcases le_total s (a-ε) with h|h
    · exact h.trans hr
    · exact hm (show s ∈ I from ⟨⟨h,hout s hs⟩,hs⟩)
  have houtside : r • u ∉ interior K.pts := by
    intro h
    have hc' : Continuous (fun t : ℝ => t • u) := continuous_id.smul continuous_const
    have he := hc'.continuousAt.eventually (mem_interior_iff_mem_nhds.mp h)
    obtain ⟨s,hs,hs'⟩ := ((he.filter_mono (nhdsWithin_le_nhds (s := Ioi r))).and
      self_mem_nhdsWithin).exists
    exact (not_lt.mpr (hmax s hs)) hs'
  obtain ⟨v,hv,hs⟩ := supporting houtside
  refine ⟨⟨r,v,hz,hmax,hv,hs,abs_le.mpr ⟨by linarith,by linarith⟩,?_⟩⟩
  have h := hs _ (hin v hv)
  rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hv,real_inner_smul_right] at h
  have h1 : ⟪v,u⟫ ≤ 1 := (bound v u hv).trans_eq hu
  have h0 : 0 ≤ ⟪v,u⟫ := by
    by_contra! h0
    linarith [mul_neg_of_pos_of_neg (show 0 < r by linarith) h0]
  rw [norm_sub_sq_real,hv,hu]
  nlinarith [mul_le_mul_of_nonneg_right hr' h0, mul_le_mul_of_nonneg_left h1 hp.le]

def normal (n : ℕ) (i : Fin n) : Plane := ray 1 (i.val * (2*π/n) + π/n)

lemma ray_inner (a : ℝ) (x : Plane) : ⟪ray 1 a,x⟫ = face a x := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct,Fin.sum_univ_two,ray,face,mul_comm]

lemma inball {n : ℕ} {R : Body} (hn : 3 ≤ n) (hR : Regular n R) :
    closedBall (0 : Plane) (apothem n) ⊆ R.pts := by
  rw [halfplanes hn hR]
  intro x hx t _
  rw [← ray_inner]
  exact (bound _ x (ray_norm zero_le_one _)).trans (by simpa [mem_closedBall] using hx)

theorem regular {R K : Body} {n : ℕ} (hn : 3 ≤ n) (hR : Regular n R) {ε : ℝ}
    (ha : ε < apothem n) (hd : hausdorffDist K.pts R.pts < ε) (i : Fin n) :
    Nonempty (Data K (normal n i) (apothem n) ε) := by
  apply construct ha hd (inball hn hR) (ray_norm zero_le_one _)
  rw [halfplanes hn hR]
  intro x hx
  rw [ray_inner]
  exact hx _ ⟨i,rfl⟩

end Polygon.Contact
