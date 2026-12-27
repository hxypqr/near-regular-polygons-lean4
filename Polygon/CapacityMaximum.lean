import Polygon.CapacityRellich

/-! The norm of a compact inclusion on the orthogonal complement of
finitely many directions is attained. -/
noncomputable section
namespace Polygon.Capacity.Maximal
open Metric Filter Set Topology
open scoped RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {T : E →L[ℝ] H} {n : ℕ}

def Perp (v : Fin n → E) (w : E) := ∀ i, ⟪v i,w⟫ = 0

def Best (T : E →L[ℝ] H) (v : Fin n → E) (w : E) : Prop :=
  Perp v w ∧ ‖w‖ = 1 ∧ ∀ z, Perp v z → ‖T z‖^2 ≤ ‖T w‖^2 * ‖z‖^2

variable [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [CompleteSpace H]

theorem attain (hc : IsCompactOperator T) (hi : Function.Injective T)
    (v : Fin n → E) (hn : ∃ w, Perp v w ∧ ‖w‖ = 1) :
    ∃ w, Best T v w := by
  let S := {x | Perp v x ∧ ‖x‖ ≤ 1}
  have hne : S.Nonempty := by
    obtain ⟨x,hx,h⟩ := hn
    exact ⟨x,hx,h.le⟩
  have hs : S ⊆ closedBall 0 1 := by
    intro x hx
    rw [mem_closedBall,dist_zero_right]
    exact hx.2
  have hcp := (hc.isCompact_closure_image_closedBall 1).of_isClosed_subset
    isClosed_closure (closure_mono (image_mono hs))
  obtain ⟨y,hy,hm⟩ := hcp.exists_isMaxOn (hne.image T).closure continuous_norm.continuousOn
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp hy
  choose z hz he using hu
  obtain ⟨φ,w,hφ,hw,hT⟩ := compact_subseq hc z (fun i => (hz i).2)
  have heq : T w = y := tendsto_nhds_unique hT
    ((ht.comp hφ.tendsto_atTop).congr' (Eventually.of_forall fun i => (he _).symm))
  have hp : Perp v w := by
    intro i
    rw [real_inner_comm]
    exact tendsto_nhds_unique (hw (v i)) (tendsto_const_nhds.congr' (Eventually.of_forall fun k =>
      by dsimp only; rw [real_inner_comm]; exact ((hz (φ k)).1 i).symm))
  have hle : ‖w‖ ≤ 1 := by
    have hh := le_of_tendsto (hw w) (Eventually.of_forall fun i =>
      (real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg w) (hz (φ i)).2))
    rw [real_inner_self_eq_norm_sq] at hh
    nlinarith
  have hmax (x : E) (hx : Perp v x) : ‖T x‖ ≤ ‖x‖ * ‖T w‖ := by
    by_cases h : x = 0
    · simp [h]
    have hx' := norm_pos_iff.mpr h
    have hs' : ‖x‖⁻¹ • x ∈ S := by
      refine ⟨fun i => by rw [real_inner_smul_right,hx i,mul_zero],?_⟩
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx'),inv_mul_cancel₀ hx'.ne']
    have hd : ‖T (‖x‖⁻¹ • x)‖ ≤ ‖y‖ := hm (subset_closure (mem_image_of_mem _ hs'))
    rwa [map_smul,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hx'),
      inv_mul_le_iff₀ hx',← heq] at hd
  have hw' : T w ≠ 0 := by
    obtain ⟨x,hx,hx'⟩ := hn
    intro he'
    have hx0 := hmax x hx
    rw [he',norm_zero,mul_zero] at hx0
    have hzero := norm_eq_zero.mp (le_antisymm hx0 (norm_nonneg _))
    have hx'' : x = 0 := hi (hzero.trans (map_zero T).symm)
    simp [hx''] at hx'
  refine ⟨w,hp,le_antisymm hle ?_,fun x hx => ?_⟩
  · exact (le_mul_iff_one_le_left (norm_pos_iff.mpr hw')).mp (hmax w hp)
  exact (pow_le_pow_left₀ (norm_nonneg _) (hmax x hx) 2).trans_eq (by rw [mul_pow,mul_comm])

end Polygon.Capacity.Maximal
