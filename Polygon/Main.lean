import Polygon.Local
import Polygon.Compact
import Polygon.Regular

/-! Global finite-spectrum stability and exact identification under the
listed geometric and spectral hypotheses. -/
noncomputable section
open Metric Real Filter Topology
namespace Polygon
variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exponents in the polygon comparison and in the convex-cut estimate
are kept separate until the final step. -/
def Exponent (n : ℕ) (α : ℝ) : Prop :=
  0 < α ∧ α ≤ 1 / (n:ℝ) ∧ α < ((n:ℝ)-2)/(2*n)

lemma sharp_exponent (hn : 5 ≤ n) : Exponent n (1 / (n:ℝ)) := by
  have h : 5 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp : (0:ℝ) < n := by linarith
  refine ⟨by positivity, le_rfl, ?_⟩
  rw [div_lt_div_iff₀ hp (by positivity)]
  nlinarith

lemma low_exponent (hn : 3 ≤ n) (hl : n ≤ 4) {α : ℝ} (h : 0 < α)
    (hu : α < ((n:ℝ)-2)/(2*n)) : Exponent n α := by
  have hp : (0:ℝ) < n := by positivity
  have hm : (n:ℝ) ≤ 4 := by exact_mod_cast hl
  refine ⟨h, hu.le.trans ?_, hu⟩
  rw [div_le_div_iff₀ (by positivity) hp]
  nlinarith

/-- These are independent of matching spectral observations. The polygon
estimate concerns arbitrary nearby pairs of polygons. The second involves
only a competitor and its own outer polygon. -/
structure Geometry (D : Chart n R E) where
  r : ℝ
  C : ℝ
  radius : 0 < r
  pos : 0 < C
  polygon : ∀ P Q, NGon n P → NGon n Q → gap P R < r → gap Q R < r →
    ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) Q.pts ≤
      C * ‖D.p Q - D.p P‖ ^ (1 / (n:ℝ))
  cut : ∀ α : ℝ, 0 < α → α < ((n:ℝ)-2)/(2*n) →
    ∃ s L : ℝ, 0 < s ∧ 0 < L ∧ ∀ K, gap K R < s →
      hausdorffDist (D.Q K).pts K.pts ≤ L * (loss D.Q K)^α

theorem Chart.close_uniform (D : Chart n R E) {r : ℝ} (hr : 0 < r) :
    ∃ u > 0, ∀ K, gap K R < u → gap (D.Q K) R < r := by
  by_contra! h
  choose K hk hbad using fun i : ℕ => h (step i) (step_pos i)
  have hq := D.close (approaches_of_lt hk)
  unfold Approaches at hq
  obtain ⟨i, hi⟩ := (hq.eventually (gt_mem_nhds hr)).exists
  exact (not_lt_of_ge (hbad i)) hi

/-- Global cost bound. K has no proximity or boundary regularity hypothesis. -/
theorem Chart.global_cost [FiniteDimensional ℝ E] (D : Chart n R E)
    (S : SpectrumFacts) (cuts : D.CutLimits) (B : CompactInputs R)
    (hrig : ∀ W, eigen W = eigen R → Congruent W R) {r : ℝ} (hr : 0 < r) :
    ∃ (ε C : ℝ) (J : ℕ), 0 < ε ∧ 0 < C ∧ 0 < J ∧
      ∀ P K, NGon n P → gap P R < ε → ∀ δ, 0 ≤ δ → δ ≤ ε → Matches P K J δ →
        gap K R < r ∧ D.cost P K ≤ C * δ := by
  obtain ⟨s, C, J, hs, hC, hJ, hl⟩ := D.finite_local S cuts
  obtain ⟨u, I, hu, hg⟩ := localize B hrig (lt_min hr hs)
  refine ⟨min u s, C, max I J, lt_min hu hs, hC, hJ.trans_le (le_max_right _ _), ?_⟩
  intro P K hP hp δ hδ hd hm
  have hk := hg P K (lt_min_iff.mp hp).1 (fun j hj =>
    (hm.mono (le_max_left _ _) j hj).trans (hd.trans (min_le_left _ _)))
  exact ⟨(lt_min_iff.mp hk).1, hl P K hP (lt_min_iff.mp hp).2
    (lt_min_iff.mp hk).2 δ hδ (hm.mono (le_max_right _ _))⟩

def Stability (n : ℕ) (R : Body) (α : ℝ) : Prop :=
  ∃ (ε C : ℝ) (J : ℕ), 0 < ε ∧ 0 < C ∧ 0 < J ∧
    ∀ P K, NGon n P → gap P R < ε → ∀ δ : ℝ, 0 ≤ δ → δ ≤ ε → Matches P K J δ →
      ∃ e : Plane ≃ᵢ Plane, hausdorffDist (e '' P.pts) K.pts ≤ C * δ ^ α

def Rigidity (n : ℕ) (R : Body) : Prop :=
  ∃ ε > 0, ∀ P K, NGon n P → gap P R < ε → eigen P = eigen K → Congruent P K

theorem Stability.unique {α : ℝ} (h : Stability n R α) (ha : 0 < α) : Rigidity n R := by
  obtain ⟨ε, C, J, hε, _, _, hs⟩ := h
  refine ⟨ε, hε, ?_⟩
  intro P K hp hr he
  obtain ⟨e, hfit⟩ := hs P K hp hr 0 le_rfl hε.le (fun j _ => by simp [he])
  rw [Real.zero_rpow ha.ne', mul_zero] at hfit
  exact congruent_of_fit hfit

theorem finite_spectrum [FiniteDimensional ℝ E] (hn : 3 ≤ n) (hR : Regular n R)
    (S : SpectrumFacts) (B : CompactInputs R) (A : ErosionInputs n R)
    (D : Chart n R E) (cuts : D.CutLimits) (G : Geometry D)
    {α : ℝ} (ha : Exponent n α) : Stability n R α := by
  obtain ⟨s, L, hs, hL, hcut⟩ := G.cut α ha.1 ha.2.2
  obtain ⟨u, hu, hq⟩ := D.close_uniform G.radius
  obtain ⟨ε, C, J, hε, hC, hJ, control⟩ :=
    D.global_cost S cuts B (regular_unique hn hR A) (lt_min hs hu)
  have hG := G.pos
  refine ⟨min (min ε G.r) 1, G.C * C ^ (1/(n:ℝ)) + L * C ^ α, J,
    lt_min (lt_min hε G.radius) zero_lt_one, by positivity, hJ, ?_⟩
  intro P K hP hp δ hδ hd hm
  have hp' := lt_min_iff.mp (lt_min_iff.mp hp).1
  have hd' := le_min_iff.mp hd
  obtain ⟨hk, hc⟩ := control P K hP hp'.1 δ hδ (le_min_iff.mp hd'.1).1 hm
  obtain ⟨hsK, huK⟩ := lt_min_iff.mp hk
  obtain ⟨e, hpoly⟩ := G.polygon _ _ hP (D.polygon K) hp'.2 (hq K huK)
  have hpos := D.loss_nonneg S K
  have hn' : (0:ℝ) < n := by positivity
  have ht := hausdorffEDist_ne_top_of_nonempty_of_bounded (P.nonempty.image e)
    (D.Q K).nonempty (P.compact.image e.continuous).isBounded (D.Q K).compact.isBounded
  refine ⟨e, (hausdorffDist_triangle ht).trans ?_⟩
  rw [add_mul]
  apply add_le_add
  · refine hpoly.trans ?_
    have hz : ‖D.p (D.Q K) - D.p P‖ ≤ C * δ :=
      (le_add_of_nonneg_left hpos).trans hc
    calc
      _ ≤ G.C * (C * δ) ^ (1/(n:ℝ)) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg _) hz (by positivity)) hG.le
      _ ≤ _ := by
        rw [Real.mul_rpow hC.le hδ, ← mul_assoc]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rcases hδ.eq_or_lt with h0 | h0
        · rw [← h0, Real.zero_rpow (by positivity : 1/(n:ℝ) ≠ 0),
            Real.zero_rpow ha.1.ne']
        exact Real.rpow_le_rpow_of_exponent_ge h0 hd'.2 ha.2.1
  · refine (hcut K hsK).trans ?_
    have hb : loss D.Q K ≤ C * δ := (le_add_of_nonneg_right (norm_nonneg _)).trans hc
    rw [mul_assoc, ← Real.mul_rpow hC.le hδ]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos hb ha.1.le) hL.le

/-- The reduction of the full-neighborhood assertion, including the three
exceptional orders. No existence of the input objects is asserted. -/
theorem near_regular [FiniteDimensional ℝ E] (hn : 3 ≤ n) (hR : Regular n R)
    (S : SpectrumFacts) (B : CompactInputs R) (A : ErosionInputs n R)
    (D : Chart n R E) (cuts : D.CutLimits) (G : Geometry D) : Rigidity n R := by
  have hp : (0:ℝ) < n := by positivity
  have hu : 0 < ((n:ℝ)-2)/(2*n) := by
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast hn
    exact div_pos (by linarith) (by positivity)
  have ha : Exponent n (min (1/(n:ℝ)) (((n:ℝ)-2)/(2*n)/2)) :=
    ⟨lt_min (by positivity) (half_pos hu), min_le_left _ _,
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self hu)⟩
  exact (finite_spectrum hn hR S B A D cuts G ha).unique ha.1

end Polygon
