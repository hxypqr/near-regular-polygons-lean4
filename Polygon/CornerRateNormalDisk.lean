import Polygon.CornerRateAreaLaw

/-! Limit area of a tangential polygon and the two mixed-area
coefficients for the limiting normal support. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped Pointwise

def unitDisk : Set Plane := closedBall 0 1

lemma disk_figure : Figure unitDisk :=
  ⟨isCompact_closedBall _ _,convex_closedBall _ _,⟨0,mem_closedBall_self zero_le_one⟩⟩

/-- Nested and dense normal fans. No area or expectation field. -/
structure Fans (S : Set ℝ) where
  count : ℕ → ℕ
  angle : ∀ k, Fin (count k) → ℝ
  gap : ∀ k, Fin (count k) → ℝ
  order : ∀ k, Cyclic (angle k) (gap k)
  nested : Monotone (fun k => range (angle k))
  dense : closure (⋃ k, range (angle k)) = closure S

namespace Fans

variable {S : Set ℝ} (F : Fans S)

lemma disk_inter :
    (⋂ k, Cyclic.tangentSet (F.angle k)) = normalOuter S unitDisk := by
  rw [← normalOuter_closure disk_figure.compact S,← F.dense,
    normalOuter_closure disk_figure.compact]
  ext x
  rw [mem_iInter]
  constructor
  · intro h t ht
    obtain ⟨k,hk⟩ := mem_iUnion.mp ht
    obtain ⟨i,rfl⟩ := hk
    rw [unitDisk,unit_support]
    exact h k i
  intro h k i
  simpa only [unitDisk,unit_support] using h (F.angle k i) (mem_iUnion.mpr ⟨k,mem_range_self i⟩)

lemma disk_decreasing : Antitone (fun k => Cyclic.tangentSet (F.angle k)) := by
  intro i j hij x hx k
  obtain ⟨l,he⟩ := F.nested hij (mem_range_self k)
  rw [← he]
  exact hx l

include F in
lemma disk_compact : IsCompact (normalOuter S unitDisk) := by
  refine (F.order 0).tangent_compact.of_isClosed_subset (normalOuter_closed _ _) ?_
  rw [← F.disk_inter]
  exact iInter_subset _ 0

def tangentBody (F : Fans S) : Body where
  pts := normalOuter S unitDisk
  compact := F.disk_compact
  convex := by
    intro x hx y hy a b ha hb hab t ht
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    refine (add_le_add (mul_le_mul_of_nonneg_left (hx t ht) ha)
      (mul_le_mul_of_nonneg_left (hy t ht) hb)).trans_eq ?_
    rw [← add_mul,hab,one_mul]
  inside := ⟨0,interior_maximal
    (ball_subset_closedBall.trans (disk_figure.inside_outer S))
      isOpen_ball (mem_ball_self zero_lt_one)⟩

theorem disk_limit :
    Tendsto (fun k => ∑ i, tan (F.gap k i/2)) atTop (𝓝 (area F.tangentBody)) := by
  have ht := tendsto_measure_iInter_atTop (μ:=volume)
    (fun k => (F.order k).tangent_compact.measurableSet.nullMeasurableSet)
    F.disk_decreasing ⟨0,(F.order 0).tangent_compact.measure_ne_top⟩
  rw [F.disk_inter] at ht
  have hlim : Tendsto (fun k => volume.real (Cyclic.tangentSet (F.angle k))) atTop
      (𝓝 (area F.tangentBody)) :=
    (ENNReal.tendsto_toReal F.disk_compact.measure_ne_top).comp ht
  apply hlim.congr
  intro k
  rw [Cyclic.tangent_eq]
  change volume.real (fanOuter (F.angle k) unitDisk) = _
  rw [(F.order k).area_fan disk_figure.compact disk_figure.nonempty
    (fun _ => by rw [unitDisk,unit_support]; norm_num)]
  apply Finset.sum_congr rfl
  intro i _
  rw [gapSample,unitDisk,unit_support,unit_support,gap_disk_value ((F.order k).gap i)]

/-- Concentration on the prescribed support yields the perimeter
identity. The normal data may use a different angular cut. -/
lemma mixed_perimeter (P : PlanarLaw) (K : Body)
    (hS : ∀ᵐ θ ∂(P.surface K).ν, θ ∈ closure (saturate S)) :
    crossArea K.pts F.tangentBody.pts = perimeter K := by
  let D := P.surface K
  haveI := D.finite
  have he : support F.tangentBody.pts =ᵐ[D.ν] (fun _ => (1:ℝ)) := by
    have hsub : saturate S ⊆ {t | support F.tangentBody.pts t = 1} := by
      rintro t ⟨u,hu,hf⟩
      change support (normalOuter S unitDisk) t = 1
      rw [face_support_congr hf,disk_figure.support_outer hu,unitDisk,unit_support]
    have hc := isClosed_eq (support_continuous F.tangentBody.compact)
      (continuous_const (y:=(1:ℝ)))
    exact hS.mono fun _ hh => closure_minimal hsub hc hh
  rw [← D.formula _ (figure_body F.tangentBody),surfaceIntegral,integral_congr_ae he,
    integral_const,D.total,smul_eq_mul,mul_one]

end Fans

/-- The equality case of the ordinary planar mixed area inequality. -/
def MixedEquality : Prop := ∀ K Q : Body,
  crossArea K.pts Q.pts ^ 2 = 4 * area K * area Q →
    ∃ a : ℝ, 0 < a ∧ ∃ v : Plane, (fun x => v+x) '' K.pts = a • Q.pts

lemma turn_circumscribed (S : Set ℝ) (φ b : ℝ) :
    ∃ e : Plane ≃ᵢ Plane, e '' circumscribed S 0 b = circumscribed S φ b := by
  let u := LinearIsometryEquiv.ofSurjective (frame φ)
    (LinearMap.surjective_of_injective (f:=(frame φ).toLinearMap) (frame φ).injective)
  have hf (x : Plane) (θ : ℝ) : face θ (u x) = face (θ+φ) x := by
    change face θ (frame φ x) = _
    rw [add_comm θ φ,turn_right]
    change cos θ * face φ x + sin θ * tangent φ x = _
    ring
  refine ⟨u.symm.toIsometryEquiv,?_⟩
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩ t ht
    change face (t+φ) (u.symm y) ≤ b
    rw [← hf,LinearIsometryEquiv.apply_symm_apply]
    simpa using hy t ht
  intro h
  refine ⟨u x,fun t ht => ?_,u.symm_apply_apply x⟩
  rw [add_zero,hf]
  exact h t ht

theorem Fans.homothetic {S : Set ℝ} (F : Fans S) (K : Body) (hm : MixedEquality)
    (he : crossArea K.pts F.tangentBody.pts ^ 2 = 4 * area K * area F.tangentBody) :
    Homothetic K S := by
  obtain ⟨a,ha,v,hv⟩ := hm _ _ he
  have heq : F.tangentBody.pts = circumscribed S 0 1 := by
    change normalOuter S unitDisk = _
    simp [normalOuter,unitDisk,circumscribed,unit_support]
  rw [heq,dilation _ _ _ ha,mul_one] at hv
  intro φ
  obtain ⟨e,he⟩ := turn_circumscribed S φ a
  refine ⟨(IsometryEquiv.addLeft v).trans e,a,ha,?_⟩
  change (e ∘ (fun x => v+x)) '' K.pts = _
  rw [Set.image_comp,hv,he]

end Polygon.CornerRate
