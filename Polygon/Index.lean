import Polygon.Bump

/-! Ordered variational eigenvalues and canonical cutoffs after a complete
cluster. The only analytic requirement for the cutoffs is summability at
a single positive time. -/
noncomputable section
namespace Polygon
open Module Set Filter Real Topology

lemma admissible_down {K : Body} {i j : ℕ} {b : ℝ} (h : i ≤ j)
    (ha : admissible K j b) : admissible K i b := by
  obtain ⟨V,hV,hj,hb⟩ := ha
  have hi : i+1 ≤ finrank ℝ V := by omega
  let B := Module.finBasis ℝ V
  let g := V.subtype ∘ (B ∘ Fin.castLE hi)
  have hg : LinearIndependent ℝ g :=
    (B.linearIndependent.comp _ (Fin.castLE_injective hi)).map' _
      (LinearMap.ker_eq_bot.mpr V.injective_subtype)
  let W := Submodule.span ℝ (range g)
  have hw : W ≤ V := Submodule.span_le.mpr (by
    rintro _ ⟨i,rfl⟩
    exact (B _).property)
  have hw' : FiniteDimensional ℝ W :=
    FiniteDimensional.of_injective (Submodule.inclusion hw) (Submodule.inclusion_injective hw)
  refine ⟨W,hw',?_,fun x hx => hb x (hw hx)⟩
  exact (finrank_span_eq_card hg).trans (Fintype.card_fin _)

theorem eigen_ordered (K : Body) : Monotone (eigen K) := by
  intro i j hij
  refine le_csInf (show {b | admissible K j b}.Nonempty from Trials.exists_admissible K j) ?_
  intro b hb
  apply csInf_le (show BddBelow {r | admissible K i r} from ⟨0, fun _ h => admissible_nonneg h⟩)
  exact admissible_down hij hb

theorem unbounded_spectrum {K : Body} {t : ℝ} (ht : 0 < t)
    (h : Summable (fun j => exp (-t*eigen K j))) : Tendsto (eigen K) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [h.tendsto_atTop_zero.eventually (gt_mem_nhds (exp_pos (-t*b)))] with j hj
  exact (lt_of_mul_lt_mul_left (by linarith [exp_lt_exp.mp hj] : t*b < t*eigen K j) ht.le).le

theorem cluster_count {R : Body} (hz : Tendsto (eigen R) atTop atTop) (H : ℝ) :
    ∃ m : ℕ, ∀ j : ℕ, j < m ↔ eigen R j ≤ H := by
  have h : ∃ j, H < eigen R j := (hz.eventually_gt_atTop H).exists
  refine ⟨Nat.find h,fun j => ⟨fun hj => le_of_not_gt (Nat.find_min h hj),?_⟩⟩
  exact fun he => lt_of_not_ge fun hj =>
    he.not_gt ((Nat.find_spec h).trans_le (eigen_ordered R hj))

theorem complete_counts {R : Body} (hz : Tendsto (eigen R) atTop atTop)
    {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ i j, j < m i ↔ eigen R j ≤ u i := by
  choose m hm using fun i => cluster_count hz (u i)
  refine ⟨m,tendsto_atTop.2 ?_,hm⟩
  intro b
  filter_upwards [hu.eventually_ge_atTop (eigen R b)] with i hi
  exact ((hm i b).mpr hi).le

/-- Canonical cofinal truncations containing the entire cluster of each
index. No ordering of eigenvectors in a multiple eigenspace is involved. -/
theorem full_clusters {R : Body} {t : ℝ} (ht : 0 < t)
    (h : Summable (fun j => exp (-t*eigen R j))) :
    ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧ ∀ i j, j < m i ↔ eigen R j ≤ eigen R i :=
  complete_counts (unbounded_spectrum ht h) (unbounded_spectrum ht h)

end Polygon
