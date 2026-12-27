import Polygon.Selection
import Polygon.Bump

/-! Continuity by two contractions. Given an interior disk in the limit,
the approximating bodies contain a smaller common disk. Only the variational
scaling law is needed for comparison. -/
noncomputable section
open Set Filter Topology Metric
namespace Polygon.Selection

def Scaling : Prop :=
  ∀ (P K : Body) (e : Plane ≃ᵢ Plane) (c : Plane) (a : ℝ), 0 < a →
    (∀ x ∈ P.pts, c + a • (e x - c) ∈ K.pts) → ∀ j, a^2 * eigen K j ≤ eigen P j

theorem inner {P K : Body} {e : Plane ≃ᵢ Plane} {r : ℝ} {y : Plane}
    (hr : 0 < r) (hd : hausdorffDist (e '' P.pts) K.pts < r)
    (hb : closedBall y r ⊆ e '' P.pts) : y ∈ K.pts := by
  by_contra h
  obtain ⟨L,u,sep,hu⟩ := geometric_hahn_banach_closed_point K.convex K.compact.isClosed h
  obtain ⟨v,hv,hm⟩ := (isCompact_closedBall (0 : Plane) r).exists_isMaxOn
    ⟨0, mem_closedBall_self hr.le⟩ L.continuous.continuousOn
  have hy : y + v ∈ closedBall y r := by simpa [mem_closedBall,dist_eq_norm] using hv
  have fin := hausdorffEDist_ne_top_of_nonempty_of_bounded (P.nonempty.image e)
    K.nonempty (P.compact.image e.continuous).isBounded K.compact.isBounded
  obtain ⟨z,hz,hdz⟩ := exists_dist_lt_of_hausdorffDist_lt (hb hy) hd fin
  have hw : y + v - z ∈ closedBall (0 : Plane) r := by
    rw [mem_closedBall,dist_zero_right, ← dist_eq_norm]
    exact hdz.le
  have upper : L (y+v-z) ≤ L v := hm hw
  rw [map_sub,map_add] at upper
  linarith [sep z hz]

theorem flip {P K : Body} {e : Plane ≃ᵢ Plane} {r : ℝ}
    (hd : hausdorffDist (e '' P.pts) K.pts < r) :
    hausdorffDist (e.symm '' K.pts) P.pts < r := by
  rw [← hausdorffDist_image e.isometry, Set.image_image, hausdorffDist_comm]
  simpa only [IsometryEquiv.apply_symm_apply, Set.image_id'] using hd

theorem contracted {P K : Body} {e : Plane ≃ᵢ Plane} {r a : ℝ} {c : Plane}
    (hr : 0 < r) (ha : 0 < a) (ha' : a < 1) (hp : closedBall c r ⊆ P.pts)
    (hd : hausdorffDist (e '' P.pts) K.pts < (1-a)*r) :
    ∀ x ∈ P.pts, e c + a • (e x - e c) ∈ K.pts := by
  have hb : 0 < 1-a := sub_pos.mpr ha'
  intro x hx
  refine inner (mul_pos hb hr) hd ?_
  intro z hz
  let w := (1-a)⁻¹ • (z - (e c + a • (e x - e c)))
  have hnorm : ‖w‖ ≤ r := by
    unfold w
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ (1-a)⁻¹),
      inv_mul_le_iff₀ hb, ← dist_eq_norm]
    exact mem_closedBall.mp hz
  have hmem : e.symm (e c + w) ∈ P.pts := by
    apply hp
    rw [mem_closedBall, ← e.dist_eq, e.apply_symm_apply]
    simpa [dist_eq_norm] using hnorm
  have hc : Convex ℝ (e '' P.pts) :=
    P.convex.affine_image e.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
  have hm : e c + w ∈ e '' P.pts := ⟨_,hmem,e.apply_symm_apply _⟩
  have hy := hc hm (mem_image_of_mem e hx) hb.le ha.le (sub_add_cancel _ _)
  have heq : (1-a) • (e c + w) + a • e x = z := by
    rw [smul_add,show (1-a) • w = z - (e c + a • (e x - e c)) from smul_inv_smul₀ hb.ne' _]
    module
  exact heq ▸ hy

lemma two_sides (S : Scaling) {P K : Body} {r a : ℝ} {c : Plane}
    (hr : 0 < r) (ha : 0 < a) (ha' : a < 1)
    (hb : closedBall c (2*r) ⊆ K.pts) (hd : gap P K < (1-a)*r) (j : ℕ) :
    a^2 * eigen K j ≤ eigen P j ∧ eigen P j ≤ eigen K j / a^2 := by
  obtain ⟨e, he⟩ := exists_lt_of_ciInf_lt (f := fun e : Plane ≃ᵢ Plane =>
    hausdorffDist (e '' P.pts) K.pts) hd
  have hf := flip he
  have hp : closedBall (e.symm c) r ⊆ P.pts := by
    intro z hz
    refine inner hr (hf.trans (by nlinarith)) ?_
    intro w hw
    refine ⟨e w, hb ?_, e.symm_apply_apply w⟩
    rw [mem_closedBall, ← e.symm.dist_eq, e.symm_apply_apply]
    exact (dist_triangle _ z _).trans (by
      rw [two_mul]
      exact add_le_add (mem_closedBall.mp hw) (mem_closedBall.mp hz))
  exact ⟨S P K e (e (e.symm c)) a ha (contracted hr ha ha' hp he) j,
    (le_div_iff₀' (by positivity : 0 < a^2)).mpr (S K P e.symm (e.symm c) a ha
      (contracted hr ha ha' ((closedBall_subset_closedBall (by linarith : r ≤ 2*r)).trans hb) hf) j)⟩

theorem spectral_continuity (S : Scaling) {P : ℕ → Body} {K : Body}
    (hp : Approaches P K) (j : ℕ) :
    Tendsto (fun i => eigen (P i) j) atTop (𝓝 (eigen K j)) := by
  obtain ⟨c,hc⟩ := K.inside
  obtain ⟨b,hb,hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (mem_interior_iff_mem_nhds.mp hc)
  let r := b/2
  have hr : 0 < r := half_pos hb
  have hi : closedBall c (2*r) ⊆ K.pts := by rw [show 2*r = b by dsimp [r]; ring]; exact hball
  let a := fun i => 1 - (gap (P i) K + step i)/r
  unfold Approaches at hp
  have ha : Tendsto a atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1:ℝ))).sub ((hp.add step_lim).div_const r)
  have hbound : ∀ᶠ i in atTop, a i ^ 2 * eigen K j ≤ eigen (P i) j ∧
      eigen (P i) j ≤ eigen K j / (a i)^2 := by
    filter_upwards [ha.eventually (lt_mem_nhds zero_lt_one)] with i hl
    apply two_sides S hr hl _ hi _ j
    · exact sub_lt_self _ (div_pos (add_pos_of_nonneg_of_pos (gap_nonneg _ _) (step_pos _)) hr)
    · dsimp [a]
      rw [sub_sub_cancel, div_mul_cancel₀ _ hr.ne']
      exact lt_add_of_pos_right _ (step_pos i)
  have lower := (ha.pow 2).mul_const (eigen K j)
  have upper := (tendsto_const_nhds (x := eigen K j)).div (ha.pow 2) (by norm_num)
  rw [one_pow,one_mul] at lower
  rw [one_pow,div_one] at upper
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
    (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2)

end Polygon.Selection
