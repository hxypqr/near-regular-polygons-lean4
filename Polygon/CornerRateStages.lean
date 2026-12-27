import Polygon.CornerRateNested
import Polygon.CornerRateReference

/-! The two areas associated with closed normal data. Finite normal
approximations identify both numerical limits with geometric areas.
Only the support distributions and the geometric meaning of the
comparison variable remain as input to the expectation argument. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body}
  {N : NormalData K} {n : ℕ}

lemma unit_support (θ : ℝ) : support (closedBall (0:Plane) 1) θ = 1 := by
  have hc := isCompact_closedBall (0:Plane) 1
  have hne : (closedBall (0:Plane) 1).Nonempty := ⟨0,mem_closedBall_self zero_le_one⟩
  apply le_antisymm ((le_norm_self _).trans (support_le hc hne θ (Subset.refl _)))
  have hr : ray 1 θ ∈ closedBall (0:Plane) 1 := by
    rw [mem_closedBall,dist_zero_right]
    apply le_of_sq_le_sq _ zero_le_one
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [ray,Real.cos_sq_add_sin_sq]
  have he := (support_max hc hne θ).choose_spec.2.2 _ hr
  simpa [Tangential.eval] using he

lemma gap_disk_value {δ : ℝ} (hd : δ ∈ Ioo 0 π) : gapArea δ 1 1 = tan (δ/2) := by
  have h₀ := hd.1
  have hπ := hd.2
  have hcos : 0 < cos (δ/2) := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by linarith⟩
  have h : 2*(δ/2) = δ := by ring
  have hs := sin_two_mul (δ/2)
  have hc := cos_two_mul (δ/2)
  rw [h] at hs hc
  rw [gapArea,div_eq_iff (sin_pos_of_pos_of_lt_pi h₀ hπ).ne',tan_eq_sin_div_cos,hs,hc]
  field_simp
  linarith only [sin_sq_add_cos_sq (δ/2)]

theorem Stages.disk_area (F : Stages N) :
    volume.real (circumscribed N.normalsSet 0 1) = N.W := by
  let D := closedBall (0:Plane) 1
  have ho : normalOuter N.normalsSet D = circumscribed N.normalsSet 0 1 := by
    simp [normalOuter,circumscribed,D,unit_support]
  rw [← ho]
  have h := F.area_limit (isCompact_closedBall (0:Plane) 1)
    ⟨0,mem_closedBall_self zero_le_one⟩ (fun _ _ => by rw [unit_support]; norm_num)
  apply tendsto_nhds_unique h
  apply N.disk.congr
  intro k
  apply Finset.sum_congr rfl
  intro i _
  rw [gapSample,unit_support,unit_support,gap_disk_value ((F.order k).gap i)]

theorem Stages.outer_expected (F : Stages N) (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (hp : ∀ d ∈ Ioo (0:ℝ) π, ProjectionPair L d)
    (D : Bounds L K)
    (he : ∀ᵐ ω ∂L.μ, D.outer ω = volume.real (normalOuter N.normalsSet (L.path ω))) :
    (∫ ω, D.outer ω ∂L.μ) = N.B :=
  (integral_congr_ae he).trans (F.expected hc ht hp)

/-- The full erosion interface without reference, expectation, ratio,
or second-order heat-limit hypotheses. -/
def geometry_of_stages (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (normals : ∀ P, NormalData P) (bounds : ∀ P, Bounds L P)
    (F : ∀ P, Stages (normals P))
    (hc : ∀ ω, IsCompact (L.path ω)) (ht : ProjectionTail L)
    (hp : ∀ d ∈ Ioo (0:ℝ) π, ProjectionPair L d)
    (he : ∀ P, ∀ᵐ ω ∂L.μ,
      (bounds P).outer ω = volume.real (normalOuter (normals P).normalsSet (L.path ω))) :
    Geometry n K Ω :=
  geometry_of_projection hn hK L normals bounds
    (fun P => (F P).outer_expected hc ht hp (bounds P) (he P)) hc ht (hp _ (turn_mem hn))

end Polygon.CornerRate
