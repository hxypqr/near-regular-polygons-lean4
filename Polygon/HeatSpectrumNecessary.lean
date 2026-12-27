import Polygon.HeatSpectrumSelect
import Polygon.SharpTruncateHeatEndpoint

/-! # Exact ranges of exponents for fixed measurement schemes -/
noncomputable section
namespace Polygon
open Set Metric
variable {n m : ℕ} {R : Body} {α b : ℝ}

/-- Works for every finite list, even if repetitions are allowed. -/
theorem heat_necessary (hn : 3 ≤ n) (hR : Regular n R)
    {ι : Type} [Fintype ι] {t : ι → ℝ} (ht : ∀ i, 0 < t i)
    (ha : 0 < α) (H : LocalConvexHeat n R t α) : Exponent n α := by
  refine ⟨ha,?_,lt_of_not_ge (fun h => heat_corner_obstruction hn hR ht h H)⟩
  by_contra! h
  obtain ⟨r,C,hr,hC,he⟩ := H
  obtain ⟨P,K,hP,_,hp,hk,hd,hg⟩ := heat_exponent_obstruction hn hR t ht h hr hr hC
  exact hg.not_ge (he P K hP hp hk _ (norm_nonneg _) hd.le le_rfl)

theorem GlobalConvexHeat.localize {t : Fin m → ℝ} (H : GlobalConvexHeat n R t α) :
    LocalConvexHeat n R t α := by
  obtain ⟨r,C,hr,hC,he⟩ := H
  exact ⟨r,C,hr,hC,fun P K hP hp _ => he P K hP hp⟩

theorem HeatExperiment.exact_range (hn : 3 ≤ n) (hR : Regular n R) (H : HeatExperiment n R m b) :
    ∃ t : Fin m → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
      ∀ α, 0 < α → (GlobalConvexHeat n R t α ↔ Exponent n α) ∧
        (LocalConvexHeat n R t α ↔ Exponent n α) := by
  obtain ⟨t,hi,ht,he⟩ := H
  refine ⟨t,hi,ht,fun α ha => ?_⟩
  have hs := heat_necessary hn hR (t:=t) (fun i => (ht i).1) ha
  exact ⟨⟨fun h => hs h.localize,he α⟩,⟨hs,fun a => (he α a).localize⟩⟩

theorem rank_heat_range [NeZero n] (hn : 3 ≤ n) (hR : Regular n R) (hb : 0 < b)
    (H : RankInput hn hR) :
    ∃ t : Fin (4*n) → ℝ, Function.Injective t ∧ (∀ i, t i ∈ Ioo 0 b) ∧
      ∀ α, 0 < α → (GlobalConvexHeat n R t α ↔ Exponent n α) ∧
        (LocalConvexHeat n R t α ↔ Exponent n α) :=
  (rank_heat_convex hn hR hb H).exact_range hn hR

/-- Both readings are available. The inner body can vary over all convex bodies. -/
def Pooled (n : ℕ) (R : Body) (t : Fin m → ℝ) (J : ℕ) (α : ℝ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ P K, NGon n P → gap P R < r → gap K R < r →
    ∀ δ, 0 ≤ δ → δ ≤ r → Matches P K J δ → heatError t P K ≤ δ → gap P K ≤ C * δ ^ α

theorem pooled_necessary (hn : 3 ≤ n) (hR : Regular n R)
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) {J : ℕ} (H : Pooled n R t J α) :
    α < ((n:ℝ)-2)/(2*n) := by
  by_contra! he
  obtain ⟨r,C,hr,hC,h⟩ := H
  obtain ⟨P,K,d,hP,hp,hk,_,hd,hd',h₁,h₂,hg⟩ :=
    joint_corner_counterexample hn hR ht J he hr hr hC
  exact hg.not_ge (h P K hP hp hk d hd.le hd'.le h₁ h₂)

end Polygon

