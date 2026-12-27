import Polygon.CornerRateAreaLaw
import Polygon.Reference

/-! A long segment in any fixed direction creates two disjoint
translates. The area measure must see the corresponding open semicircle. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {K : Body} {P : PlanarLaw}

lemma segment_visible (P : PlanarLaw) (K : Body) (t : ℝ) :
    ∃ θ ∈ (P.surface K).ν.support, 0 < sin (θ-t) := by
  let R := 2*boxRadius K.pts + 1
  have hR : 0 < R := by unfold R; linarith [boxRadius_nonneg K.pts]
  let v := ray R (t+π/2)
  let Y := segment ℝ (0 : Plane) v
  have h₀ : (0 : Plane) ∈ Y := left_mem_segment _ _ _
  have h₁ : v ∈ Y := right_mem_segment _ _ _
  have hYc : IsCompact Y := by
    unfold Y
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  have hY : Figure Y := ⟨hYc,convex_segment _ _,⟨_,h₀⟩⟩
  have hK := figure_body K
  have hp : 0 < volume.real K.pts := area_pos K
  by_contra! hn
  have hz : crossArea K.pts Y = 0 := by
    rw [← (P.measure K.pts hK).formula Y hY,surfaceIntegral]
    apply integral_eq_zero_of_ae
    filter_upwards [Measure.support_mem_ae] with θ hθ
    show support Y θ = 0
    have hv : face θ v ≤ 0 := by
      unfold v
      rw [Tangential.eval,show θ-(t+π/2) = θ-t-π/2 by ring,Real.cos_sub_pi_div_two]
      exact mul_nonpos_of_nonneg_of_nonpos hR.le (hn θ hθ)
    obtain ⟨y,⟨a,b,_,hb,_,rfl⟩,hy,hu⟩ := support_max hY.compact hY.nonempty θ
    have h := hu 0 h₀
    rw [map_zero] at h
    refine le_antisymm ?_ h
    rw [← hy,smul_zero,zero_add,map_smul,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos hb hv
  have hm := P.minkowski hK hY
  rw [hz,zero_pow (by decide : 2 ≠ 0)] at hm
  have hvol : volume.real Y ≤ 0 := nonpos_of_mul_nonpos_right hm (by positivity)
  let Z := (fun x => x+v) '' K.pts
  have hc : IsCompact Z := K.compact.image (by fun_prop)
  have hd : Disjoint K.pts Z := by
    apply Set.disjoint_left.mpr
    rintro _ hx ⟨x,hx',rfl⟩
    have h := boxRadius_contains K.compact hx
    have h' := boxRadius_contains K.compact hx'
    rw [mem_closedBall,dist_zero_right] at h h'
    have he : ‖v‖ = R := ray_norm hR.le _
    have hu := norm_sub_le (x+v) x
    rw [add_sub_cancel_left,he] at hu
    unfold R at hu
    linarith
  have hs : K.pts ∪ Z ⊆ K.pts + Y := by
    rintro x (hx|⟨y,hy,rfl⟩)
    · exact mem_add.mpr ⟨x,hx,0,h₀,add_zero x⟩
    exact mem_add.mpr ⟨y,hy,v,h₁,rfl⟩
  have h := measureReal_mono hs ((hK.add hY).compact.measure_ne_top (μ:=volume))
  have he : volume.real Z = volume.real K.pts := by
    unfold Z
    rw [Measure.real,image_add_right,measure_preimage_add_right,Measure.real]
  rw [measureReal_union hd hc.measurableSet K.compact.measure_ne_top hc.measure_ne_top,he] at h
  unfold crossArea at hz
  linarith

end Polygon.CornerRate
