import Polygon.PolygonLocal
import Polygon.OrbitPacketSlice
import Polygon.FiniteCompact

/-! # Stability for polygonal competitors

Here both polygons have the same number of vertices. The power 1/n holds
at the endpoint since no estimate on the size of a removed cap is needed.
The compactness argument is isolated from the two-point local theorem. -/
noncomputable section
namespace Polygon
open Metric Real

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]

def LocalPolygonStability (n : ℕ) (R : Body) : Prop :=
  ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
    ∀ P K, NGon n P → NGon n K → gap P R < r → gap K R < r →
    ∀ δ : ℝ, 0 ≤ δ → Matches P K J δ →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ ^ (1 / (n:ℝ))

def PolygonStability (n : ℕ) (R : Body) : Prop :=
  ∃ (r C : ℝ) (J : ℕ), 0 < r ∧ 0 < C ∧ 0 < J ∧
    ∀ P K, NGon n P → NGon n K → gap P R < r →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ r → Matches P K J δ →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ ^ (1 / (n:ℝ))

theorem Atlas.polygon_stability (D : Atlas n R E) (gen : Generation D.a n)
    (A : PolygonEstimate D) : LocalPolygonStability n R := by
  obtain ⟨r,C,J,hr,hC,hJ,l⟩ := (D.chart gen).polygon_local
  refine ⟨min r A.r,A.C * C ^ (1 / (n:ℝ)),J,lt_min hr A.radius,
    mul_pos A.pos (Real.rpow_pos_of_pos hC _),hJ,?_⟩
  intro P K hP hK hp hk δ hδ hm
  obtain ⟨e,he⟩ := A.polygon P K hP hK (lt_min_iff.mp hp).2 (lt_min_iff.mp hk).2
  have hle : ‖D.p P - D.p K‖ ≤ C * δ :=
    l P K hP hK (lt_min_iff.mp hp).1 (lt_min_iff.mp hk).1 δ hδ hm
  refine ⟨e,he.trans ?_⟩
  rw [norm_sub_rev, mul_assoc, ← Real.mul_rpow hC.le hδ]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)) A.pos.le

theorem LocalPolygonStability.finite (h : LocalPolygonStability n R) (hn : 0 < n) :
    ∃ (r : ℝ) (J : ℕ), 0 < r ∧ 0 < J ∧
      ∀ P K, NGon n P → NGon n K → gap P R < r → gap K R < r →
      (∀ j < J, eigen P j = eigen K j) → Congruent P K := by
  obtain ⟨r,C,J,hr,_,hJ,l⟩ := h
  refine ⟨r,J,hr,hJ,?_⟩
  intro P K hP hK hp hk he
  obtain ⟨e,hfit⟩ := l P K hP hK hp hk 0 le_rfl (fun j hj => by simp [he j hj])
  rw [Real.zero_rpow (by positivity : (1 / (n:ℝ)) ≠ 0), mul_zero] at hfit
  exact congruent_of_fit hfit

theorem LocalPolygonStability.global (h : LocalPolygonStability n R)
    (rig : ∀ W, eigen W = eigen R → Congruent W R) : PolygonStability n R := by
  obtain ⟨r,C,J,hr,hC,hJ,l⟩ := h
  obtain ⟨u,I,hu,hg⟩ := localize (Selection.finite_compactness R) rig hr
  refine ⟨min u r,C,max I J,lt_min hu hr,hC,hJ.trans_le (le_max_right _ _),?_⟩
  intro P K hP hK hp δ hδ hd hm
  have hk := hg P K (lt_min_iff.mp hp).1 (fun j hj =>
    (hm.mono (le_max_left _ _) j hj).trans (hd.trans (min_le_left _ _)))
  exact l P K hP hK (lt_min_iff.mp hp).2 hk δ hδ (hm.mono (le_max_right _ _))

theorem PolygonStability.finite (h : PolygonStability n R) (hn : 0 < n) :
    ∃ (r : ℝ) (J : ℕ), 0 < r ∧ 0 < J ∧
      ∀ P K, NGon n P → NGon n K → gap P R < r →
      (∀ j < J, eigen P j = eigen K j) → Congruent P K := by
  obtain ⟨r,C,J,hr,_,hJ,l⟩ := h
  refine ⟨r,J,hr,hJ,?_⟩
  intro P K hP hK hp he
  obtain ⟨e,hfit⟩ := l P K hP hK hp 0 le_rfl hr.le (fun j hj => by simp [he j hj])
  rw [Real.zero_rpow (by positivity : (1 / (n:ℝ)) ≠ 0), mul_zero] at hfit
  exact congruent_of_fit hfit

end Polygon
