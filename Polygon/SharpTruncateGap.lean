import Polygon.SharpTruncateWidth

/-! # Uniform lower bound for the shape distance of an exposed truncation -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Set Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

variable {P K : Body} {w c : Plane} {a : ℝ}

lemma volume_pos (x : Plane) (ha : 0 < a) :
    0 < volume.real (closedBall x a) :=
  ENNReal.toReal_pos (measure_closedBall_pos volume x ha).ne'
    (isCompact_closedBall _ _).measure_ne_top

theorem gap_factor (w : Plane) (ha : 0 < a) :
    ∃ b : ℝ, 0 < b ∧ ∀ (P K : Body) (h : ℝ), K.pts ⊆ P.pts →
      (∀ u ∈ closedBall w a, a*h ≤ spanAt P u - spanAt K u) → b*h ≤ gap P K := by
  let R := a + ‖w‖
  let S := closedBall (0:Plane) R
  let T := closedBall w a
  have hR : 0 < R := by unfold R; positivity
  have hT : 0 < volume.real T := volume_pos _ ha
  have hS : 0 < volume.real S := volume_pos _ hR
  have hs : IsCompact S := isCompact_closedBall _ _
  have ht : IsCompact T := isCompact_closedBall _ _
  have hsub : T ⊆ S := by
    intro x hx
    rw [mem_closedBall] at hx
    exact mem_closedBall.mpr ((dist_triangle x w 0).trans
      (add_le_add hx (dist_zero_right _).le))
  refine ⟨volume.real T * a / (volume.real S * (2 * R)), by positivity, ?_⟩
  intro P K h hK hd
  have hp := (span_continuous P).continuousOn.integrableOn_compact (μ:=volume) hs
  have hk := (span_continuous K).continuousOn.integrableOn_compact (μ:=volume) hs
  have hlow : volume.real T * (a*h) ≤ ∫ u in S, spanAt P u - spanAt K u := by
    have hn (u : Plane) : 0 ≤ spanAt P u - spanAt K u := by
      obtain ⟨x,hx,y,hy,he,_⟩ := span_achieved K u
      rw [he]
      exact sub_nonneg.mpr (span_le (hK hx) (hK hy) _)
    have hi : IntegrableOn (fun u => spanAt P u - spanAt K u) S volume := hp.sub hk
    have hh := setIntegral_mono_on (integrableOn_const ht.measure_ne_top)
      (hi.mono_set hsub) ht.measurableSet hd
    rw [setIntegral_const,smul_eq_mul] at hh
    exact hh.trans (setIntegral_mono_set hi (Eventually.of_forall hn) (Eventually.of_forall
      fun _ hx => hsub hx))
  apply le_ciInf
  intro e
  apply le_of_forall_gt_imp_ge_of_dense
  intro δ hδ
  let L := e.toRealLinearIsometryEquiv.symm
  have hδ' := (hausdorffDist_nonneg.trans hδ.le)
  have hi : IntegrableOn (fun u => spanAt P (L u)) S volume := ((span_continuous P).comp L.continuous).continuousOn.integrableOn_compact
    (μ:=volume) hs
  have hb : (∫ u in S, spanAt P (L u) - spanAt K u) ≤ ∫ _ in S, 2 * R * δ := by
    apply setIntegral_mono_on (hi.sub hk) (integrableOn_const hs.measure_ne_top) hs.measurableSet
    intro u hu
    have hu' : ‖u‖ ≤ R := by simpa [S,mem_closedBall] using hu
    exact (span_compare e hδ u).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu' (by norm_num)) hδ')
  rw [integral_sub hi hk, setIntegral_const,smul_eq_mul] at hb
  rw [integral_sub hp hk] at hlow
  have hr : (∫ u in S, spanAt P (L u)) = ∫ u in S, spanAt P u := rotate_span P R L
  rw [hr] at hb
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [hlow,hb]

end Polygon.Sharp.Truncate
