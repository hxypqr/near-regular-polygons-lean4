import Polygon.OrbitSectorOpen
import Polygon.OrbitAngleSommerfeld

/-! # The on-diagonal value of the killed sector kernel -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Metric Tangential Construction Kernel
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

lemma no_atom (θ : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᵐ p ∂standard, Angle.maximum θ p ≠ a := by
  haveI := standard_raw.gaussian.isProbabilityMeasure
  let S := {p : Pair | a ≤ Angle.maximum θ p}
  let T := {p : Pair | a < Angle.maximum θ p}
  have ht : MeasurableSet T :=
    measurableSet_lt measurable_const (support_measurable Angle.compact θ)
  have hs : standard.real S ≤ standard.real T := by
    have hh : standard.real T = exp (-2*a^2) := Angle.tail θ a ha
    rw [hh]
    have hl : Tendsto (fun b : ℝ => exp (-2*b^2)) (𝓝[<] a) (𝓝 (exp (-2*a^2))) :=
      (show Continuous (fun b : ℝ => exp (-2*b^2)) by fun_prop).continuousWithinAt
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ha)]
      with b (hb : b < a) (hp : 0 < b)
    have he : standard.real {p | b < Angle.maximum θ p} = exp (-2*b^2) := Angle.tail θ _ hp
    rw [← he]
    exact measureReal_mono fun p h => hb.trans_le h
  have hsub : T ⊆ S := fun p h => show a ≤ Angle.maximum θ p from
    (show a < Angle.maximum θ p from h).le
  have hzero : standard (S \ T) = 0 := by
    rw [← measureReal_eq_zero_iff,measureReal_sdiff hsub ht,sub_eq_zero]
    exact hs.antisymm (measureReal_mono hsub)
  rw [ae_iff]
  exact measure_mono_null (fun p hp => by
    have he : Angle.maximum θ p = a := not_not.mp hp
    exact ⟨he.ge,not_lt.mpr he.le⟩) hzero

lemma strict_projection (x : Plane) (θ : ℝ) (p : Pair) :
    (∀ t, face θ (walk (1/2) x x p t) < 0) ↔ Angle.maximum θ p < -face θ x := by
  have he (t : T) : face θ (walk (1/2) x x p t) = face θ x + face θ (pin (planar p) t) := by
    simp [walk]
  simp_rw [he]
  obtain ⟨y,hy,hy',hub⟩ := support_max (Angle.compact p) ⟨_,Angle.bridge.origin p⟩ θ
  constructor
  · intro h
    obtain ⟨t,rfl⟩ := hy
    rw [Angle.maximum,← hy']
    linarith [h t]
  · intro h t
    have h' := hub _ (show pin (planar p) t ∈ Angle.bridge.path p from mem_range_self t)
    unfold Angle.maximum at h
    linarith

lemma stays_iff (x : Plane) (δ : ℝ) (p : Pair) :
    p ∈ stays δ (1/2) x x ↔
      Angle.maximum 0 p < -face 0 x ∧ Angle.maximum δ p < -face δ x := by
  rw [← strict_projection,← strict_projection]
  exact forall_and

lemma diagonal {δ a u : ℝ} (hd : δ ∈ Ioo 0 π) (ha : a ∈ Ioo 0 (π-δ)) (hu : 0 < u) :
    Angle.survivor δ 0 (Angle.distances δ (a,u)) =
      2*π*kernel δ (1/2) (point a u) (point a u) := by
  let x := point a u
  have hx : x ∈ cone δ := point_mem hd ha hu
  have he : standard.real (stays δ (1/2) x x) =
      Angle.survivor δ 0 (Angle.distances δ (a,u)) := by
    unfold Angle.survivor Angle.jointCDF
    simp only [zero_add]
    apply congrArg ENNReal.toReal
    apply measure_congr
    filter_upwards [no_atom 0 (neg_pos.mpr hx.1), no_atom δ (neg_pos.mpr hx.2)]
      with p hp hq
    apply propext
    change p ∈ stays δ (1/2) x x ↔ Angle.maximum 0 p ≤ (Angle.distances δ (a,u)).1 ∧
      Angle.maximum δ p ≤ (Angle.distances δ (a,u)).2
    rw [stays_iff,lt_iff_le_and_ne,lt_iff_le_and_ne (a:=Angle.maximum δ p),
      and_iff_left hp,and_iff_left hq]
    simp only [x,face_point,zero_add,neg_neg,Angle.distances]
  change _ = 2*π*kernel δ (1/2) x x
  rw [kernel,gauss,dist_self,he]
  norm_num
  field_simp
  ring

end CornerRate.Sector
end Polygon
