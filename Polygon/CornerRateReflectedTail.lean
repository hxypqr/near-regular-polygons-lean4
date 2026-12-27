import Polygon.CornerRateWindow
import Polygon.CornerRateSteiner

/-! Recover the exact tail of the bridge maximum. A crossing on a
negative endpoint window forces a strict bridge crossing. On a positive
window the reverse implication holds. The two reflected windows have
the same limiting density, so no atomlessness of the maximum is needed. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Filter Real Metric Topology ProbabilityTheory Erosion Tangential

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {B : Motion L}

namespace Motion.Reflection
variable (P : B.Reflection)
include P

lemma lower (θ t : ℝ) (ht : 0 < t) (ε : ℝ) :
    normalMass (2*t) (2*t+ε) ≤
      L.μ.real {ω | t < support (L.path ω) θ} * normalMass (-ε) 0 := by
  haveI := L.prob
  have he := P.reflect_window θ t ht (-ε) 0 ht.le
  rw [sub_zero,sub_neg_eq_add] at he
  rw [← he,← P.split]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [P.start] with ω hω
  rintro ⟨⟨u,hu⟩,hw⟩
  refine ⟨(B.passes_iff θ t ω).mp ⟨u,?_⟩,hw⟩
  have hneg : B.last θ ω < 0 := hw.2
  have hp : 0 < u.val := by
    by_contra! h
    have h' : u = Motion.startTime := Subtype.ext (le_antisymm h u.property.1)
    rw [h',hω,map_zero] at hu
    exact ht.not_ge hu
  rw [B.pin_value]
  exact hu.trans_lt (lt_sub_iff_add_lt.mpr (add_lt_of_neg_right _
    (mul_neg_of_pos_of_neg hp hneg)))

lemma upper (θ t : ℝ) (ht : 0 < t) (ε : ℝ) (he : ε ≤ t) :
    L.μ.real {ω | t < support (L.path ω) θ} * normalMass 0 ε ≤
      normalMass (2*t-ε) (2*t) := by
  haveI := L.prob
  have hi := P.reflect_window θ t ht 0 ε he
  rw [sub_zero] at hi
  rw [← hi,← P.split]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  rintro ω ⟨hm,hw⟩
  obtain ⟨u,hu⟩ := (B.passes_iff θ t ω).mpr hm
  rw [B.pin_value] at hu
  exact ⟨⟨u,hu.le.trans (sub_le_self _ (mul_nonneg u.property.1 hw.1.le))⟩,hw⟩

theorem tail : ProjectionTail L := by
  intro θ t ht
  refine normalMass_squeeze (Eventually.of_forall (P.lower θ t ht)) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds ht)] with ε hε
  exact P.upper θ t ht ε (le_of_lt hε)

end Motion.Reflection

variable {K : Body} {n : ℕ}

def reflection_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (B : Motion L) (P : B.Reflection) (h : ClassicalPolygon) : Geometry n K Ω :=
  steiner_geometry hn hK L B.compact P.tail h

end Polygon.CornerRate
