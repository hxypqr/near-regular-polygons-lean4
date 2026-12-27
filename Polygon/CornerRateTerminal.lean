import Polygon.CornerRateRelativeRadius
import Polygon.CornerRateRelativeStep

/-! The areas of the decreasing erosions tend to zero at the last
time. The resulting relative inradius inequality simultaneously
controls the discriminant and its equality case. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

variable {K : Body} {H : Set Plane} {ρ : ℝ}

lemma terminal_inter (hH : Figure H) (h0 : 0 ∈ H) (u : ℕ → ℝ)
    (hu : ∀ k, u k ∈ Ioo 0 ρ) (ht : Tendsto u atTop (𝓝 ρ)) :
    (⋂ k, erode K.pts (u k) H) = erode K.pts ρ H := by
  ext x
  rw [mem_iInter]
  constructor
  · intro hx y hy
    apply K.compact.isClosed.mem_of_tendsto
      (show Tendsto (fun k => x + u k • y) atTop (𝓝 (x + ρ • y)) from
        tendsto_const_nhds.add (ht.smul tendsto_const_nhds))
    exact Eventually.of_forall fun k => hx k y hy
  exact fun hx k => erode_nested hH h0 (hu k).1.le (hu k).2.le hx

theorem MeasureLaw.terminal (P : MeasureLaw) (K : Body) (hH : Figure H)
    (h0 : 0 ∈ H) (hp : 0 < volume.real H) :
    ∃ ρ > 0, (erode K.pts ρ H).Nonempty ∧
      area K - ρ*crossArea K.pts H + ρ^2*volume.real H ≤ 0 := by
  obtain ⟨ρ,hr,h,hz⟩ := last_time K hH h0 hp
  obtain ⟨u,hm,hu,ht⟩ := exists_seq_strictMono_tendsto' hr
  let E := fun k => erode K.pts (u k) H
  have hf (k) : Figure (E k) :=
    erode_figure K h0 ((h _ (hu k)).mono interior_subset)
  have ha : Antitone E := fun i j hij => erode_nested hH h0 (hu i).1.le (hm.monotone hij)
  have he : (⋂ k, E k) = erode K.pts ρ H := terminal_inter hH h0 u hu ht
  have hne : (erode K.pts ρ H).Nonempty := by
    rw [← he]
    exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed E
      (fun k => ha (Nat.le_succ k)) (fun k => (hf k).nonempty)
      (hf _).compact (fun k => (hf k).compact.isClosed)
  refine ⟨ρ,hr,hne,?_⟩
  have hm' := tendsto_measure_iInter_atTop (μ:=volume)
    (fun k => (hf k).compact.measurableSet.nullMeasurableSet)
    ha ⟨0,(hf 0).compact.measure_ne_top⟩
  rw [he] at hm'
  have hlim : Tendsto (fun k => volume.real (E k)) atTop
      (𝓝 (volume.real (erode K.pts ρ H))) :=
    (ENNReal.tendsto_toReal (erode_figure K h0 hne).compact.measure_ne_top).comp hm'
  rw [hz] at hlim
  have hlim' := ((tendsto_const_nhds (x:=area K)).sub (ht.mul_const (crossArea K.pts H))).add
    ((ht.pow 2).mul_const (volume.real H))
  exact le_of_tendsto_of_tendsto hlim' hlim
    (Eventually.of_forall fun k => P.relative hH h0 (hu k).1 (h _ (hu k)))

end Polygon.CornerRate
