import Polygon.CornerRateBoundary
import Polygon.Contact

/-! Monotonicity of Hausdorff perimeter. From each inner boundary
point, travel along any of its supporting unit normals until first
reaching the outer boundary. The inverse on the image is 1-Lipschitz. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology
open scoped Pointwise NNReal ENNReal RealInnerProductSpace

variable {K : Body} {Q : Set Plane} {x : Plane}

lemma outer_hit (hc : IsCompact Q) (hs : K.pts ⊆ Q) (hx : x ∈ frontier K.pts) :
    ∃ y ∈ frontier Q, ∀ p ∈ K.pts, ⟪y-x,p-x⟫ ≤ 0 := by
  obtain ⟨v,hv,h⟩ := Contact.supporting (K:=K) hx.2
  obtain ⟨R,hR,hout⟩ := hc.isBounded.subset_ball_lt 0 x
  let I := Icc 0 R ∩ (fun t : ℝ => x+t • v) ⁻¹' Q
  have hi : IsCompact I := isCompact_Icc.inter_right
    (hc.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const)))
  have hx' : x ∈ K.pts := by simpa [K.compact.isClosed.closure_eq] using hx.1
  have he : (0:ℝ) ∈ I := ⟨⟨le_rfl,hR.le⟩,by simpa using hs hx'⟩
  obtain ⟨r,⟨hr,hr'⟩,hm⟩ := hi.exists_isMaxOn ⟨_,he⟩ continuous_id.continuousOn
  have hu (t : ℝ) (ht : 0 ≤ t) (ht' : x+t • v ∈ Q) : t ≤ r := by
    have hlt := hout ht'
    rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,
      Real.norm_of_nonneg ht] at hlt
    exact hm (show t ∈ I from ⟨⟨ht,hlt.le⟩,ht'⟩)
  refine ⟨x+r • v,⟨subset_closure hr',?_⟩,?_⟩
  · intro hm'
    have hf : Continuous (fun t : ℝ => x+t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hmem := hf.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hm')
    obtain ⟨s,hs',hs''⟩ := ((hmem.filter_mono (nhdsWithin_le_nhds (s := Ioi r))).and
      self_mem_nhdsWithin).exists
    exact (not_lt.mpr (hu s (hr.1.trans (le_of_lt hs'')) hs')) hs''
  intro p hp
  rw [add_sub_cancel_left,real_inner_smul_left,inner_sub_right]
  exact mul_nonpos_of_nonneg_of_nonpos hr.1 (sub_nonpos.mpr (h p hp))

lemma separating_dist {x y z w : Plane} (h : ⟪y-x,z-x⟫ ≤ 0) (h' : ⟪w-z,x-z⟫ ≤ 0) :
    dist x z ≤ dist y w := by
  rw [dist_eq_norm,dist_eq_norm]
  have he : y-w = (y-x-(w-z)) + (x-z) := by abel
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he,norm_add_sq_real,inner_sub_left]
  rw [← neg_sub x z,inner_neg_right] at h
  linarith only [h,h',sq_nonneg ‖y-x-(w-z)‖]

theorem hausdorff_perimeter_mono (hc : IsCompact Q) (hs : K.pts ⊆ Q) :
    Measure.hausdorffMeasure 1 (frontier K.pts) ≤
      Measure.hausdorffMeasure 1 (frontier Q) := by
  classical
  choose! f hf hf' using fun x hx => outer_hit hc hs (x:=x) hx
  have hsub : frontier K.pts ⊆ K.pts := by
    rw [frontier,K.compact.isClosed.closure_eq]
    exact sdiff_subset
  have hd (x) (hx : x ∈ frontier K.pts) (z) (hz : z ∈ frontier K.pts) :
      dist x z ≤ dist (f x) (f z) :=
    separating_dist (hf' x hx z (hsub hz)) (hf' z hz x (hsub hx))
  have hi : InjOn f (frontier K.pts) := by
    intro x hx z hz he
    have h := hd x hx z hz
    rw [he,dist_self] at h
    exact dist_le_zero.mp h
  have hl : LipschitzOnWith 1 (Function.invFunOn f (frontier K.pts))
      (f '' frontier K.pts) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨z,hz,rfl⟩
    rw [hi.leftInvOn_invFunOn hx,hi.leftInvOn_invFunOn hz,NNReal.coe_one,one_mul]
    exact hd x hx z hz
  have he := hl.hausdorffMeasure_image_le (show (0:ℝ) ≤ 1 by norm_num)
  rw [hi.invFunOn_image (Subset.refl _),ENNReal.coe_one,ENNReal.one_rpow,one_mul] at he
  exact he.trans (measure_mono (image_subset_iff.mpr fun x hx => hf x hx))

end Polygon.CornerRate
