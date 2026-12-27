import Polygon.OrbitWordParamConeRetarded

/-! # Joint time and spatial measurability of the sector profile -/

noncomputable section
namespace Polygon.CornerRate.Sector
open Real MeasureTheory Filter Topology Set
variable {δ u v a b : ℝ}

open Angle.Geometric Angle.Sommerfeld Hexagon.Packet

variable {Ω : Type} [MeasurableSpace Ω] {ω : ℝ} {r s ψ t : Ω → ℝ}

lemma image_angle_mem (hω : 0 < ω) {ψ : ℝ} {j : ℤ} (h : |imageAngle ω ψ j| < π) :
    j ∈ sheets (π/ω) (π*ψ/ω) := by
  have hk : 0 < π/ω := by positivity
  have hj : index (j*(2*π)) = j :=
    (mem_cell _ _).mp ⟨by linarith [pi_pos],by linarith [pi_pos]⟩
  rw [imageAngle,abs_lt,lt_div_iff₀ hk,div_lt_iff₀ hk] at h
  rw [sheets,labels,Finset.mem_Icc]
  exact ⟨(monotone_index (show π/ω*(-π) + -(π*ψ/ω) ≤ j*(2*π) by
    linarith [h.1])).trans hj.le,hj.ge.trans (monotone_index (by linarith [h.2]))⟩

lemma primary_meas (hω : 0 < ω)
    (hr : Measurable r) (hs : Measurable s) (hψ : Measurable ψ) (ht : Measurable t) :
    Measurable (fun z => primary ω (ψ z) (r z) (s z) (t z)) := by
  let F (j : ℤ) (z : Ω) :=
    if |imageAngle ω (ψ z) j| < π then
      geometricWave (imageDistance (r z) (s z) (imageAngle ω (ψ z) j)) (t z)
    else 0
  have he : (fun z => primary ω (ψ z) (r z) (s z) (t z)) = fun z => ∑' j, F j z := by
    funext z
    symm
    refine tsum_eq_sum (s := sheets (π/ω) (π*ψ z/ω)) ?_
    intro j hj
    exact if_neg (mt (image_angle_mem hω) hj)
  rw [he]
  apply Measurable.tsum
  intro j
  simp only [F,geometricWave,imageAngle,imageDistance,launch,direct,indicator_apply,mem_Ioi]
  refine Measurable.ite (measurableSet_lt ?_ measurable_const)
    (Measurable.ite (measurableSet_lt ?_ ht) ?_ measurable_const) measurable_const <;> fun_prop

lemma emitted_meas (ω : ℝ)
    (hr : Measurable r) (hs : Measurable s) (hψ : Measurable ψ) (ht : Measurable t) :
    Measurable (fun z => emitted ω (ψ z) (r z) (s z) (t z)) := by
  simp only [emitted_eq,Angle.Sommerfeld.average]
  refine Measurable.mul (by fun_prop) ?_
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right'
    (f := fun z : Ω × ℝ => Front.weight z.2 *
      Front.angularFactor (π/ω*π) (π*ψ z.1/ω) (π/ω)⁻¹
        (Front.offset (r z.1) (s z.1) (t z.1)*z.2))
  apply Measurable.stronglyMeasurable
  simp only [Front.angularFactor,Front.offset,Front.weight,Real.arcosh]
  fun_prop

lemma retarded_meas (hω : 0 < ω)
    (hr : Measurable r) (hs : Measurable s) (hψ : Measurable ψ) (ht : Measurable t) :
    Measurable (fun z => retarded ω (ψ z) (r z) (s z) (t z)) := by
  refine (primary_meas hω hr hs hψ ht).add ?_
  simp only [diffractiveWave,launch,indicator_apply,mem_Ioi]
  exact Measurable.ite (measurableSet_lt (hr.add hs) ht)
    (emitted_meas ω hr hs hψ (ht.sub (hr.add hs))) measurable_const

lemma azimuth_meas : Measurable azimuth := by
  unfold azimuth
  exact continuous_arccos.measurable.comp (by fun_prop)

theorem retarded_pair_meas (hd : δ ∈ Ioo 0 π) {x y : Ω → Plane}
    (hx : Measurable x) (hy : Measurable y) (ht : Measurable t) :
    Measurable (fun z => retardedPair δ (x z) (y z) (t z)) := by
  have hω := sub_pos.mpr hd.2
  have hm := (cone_open δ).measurableSet
  simp only [retardedPair]
  refine Measurable.ite ((hx hm).inter (hy hm)) ?_ measurable_const
  exact (retarded_meas hω hx.norm hy.norm
    ((azimuth_meas.comp hx).sub (azimuth_meas.comp hy)) ht).sub
    (retarded_meas hω hx.norm hy.norm ((azimuth_meas.comp hx).add (azimuth_meas.comp hy)) ht)

end Polygon.CornerRate.Sector
