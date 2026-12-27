import Polygon.HeatCutoff
import Polygon.HeatFour
import Polygon.HeatSampleConvex

/-! # Four earlier times suffice to handle arbitrary nearby convex competitors -/
noncomputable section
namespace Polygon.HeatSample
open OrbitFactor CornerRate Filter Topology Set MeasureTheory
attribute [local instance] Construction.realSpace Construction.realBorel
    CornerRate.pathSpace CornerRate.pathBorel

variable {n m : ℕ} [NeZero n] {R : Body}

private def nodes (e T : ℝ) : Fin 4 → ℝ :=
  ![e^2*T,(1/2:ℝ)^2*T,(3/4:ℝ)^2*T,1^2*T]

omit [NeZero n] in
private theorem augment {t : Fin m → ℝ} {e T b : ℝ}
    (hi : Function.Injective t) (ht : ∀ i, t i ∈ Ioo T b)
    (he : 0 < e) (he' : e < 1/2) (hT : 0 < T) (hb : T < b) :
    ∃ u : Fin (m+4) → ℝ, Function.Injective u ∧ (∀ i, u i ∈ Ioo 0 b) ∧
      (∀ i, t i ∈ range u) ∧ Four.AtNodes e (fun x => x^2*T ∈ range u) := by
  have hm : StrictMono (nodes e T) := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact mul_lt_mul_of_pos_right (pow_lt_pow_left₀ he' he.le (by decide : 2 ≠ 0)) hT
    · exact mul_lt_mul_of_pos_right (by norm_num : (1/2:ℝ)^2 < (3/4:ℝ)^2) hT
    · exact mul_lt_mul_of_pos_right (by norm_num : (3/4:ℝ)^2 < 1^2) hT
  have hn (i : Fin 4) : 0 < nodes e T i ∧ nodes e T i ≤ T := by
    have hp : 0 < nodes e T 0 := mul_pos (pow_pos he 2) hT
    have hu : nodes e T 3 = T := by change (1:ℝ)^2*T = T; ring
    exact ⟨hp.trans_le (hm.monotone (Fin.zero_le _)),
      (hm.monotone (by omega : i ≤ 3)).trans_eq hu⟩
  have hmem (j : Fin 4) : nodes e T j ∈ range (Fin.append t (nodes e T)) :=
    ⟨_,Fin.append_right _ _ j⟩
  refine ⟨Fin.append t (nodes e T),Fin.append_injective_iff.mpr
    ⟨hi,hm.injective,fun i j => ((hn j).2.trans_lt (ht i).1).ne'⟩,?_,
    fun i => ⟨_,Fin.append_left _ _ i⟩,hmem 0,hmem 1,hmem 2,hmem 3⟩
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    rw [Fin.append_left]
    exact ⟨hT.trans (ht j).1,(ht j).2⟩
  · intro j
    rw [Fin.append_right]
    exact ⟨(hn j).1,(hn j).2.trans_lt hb⟩

theorem physical_tiny (hn : 3 ≤ n) (hR : Regular n R) :
    ∀ v, Four.Expansion (fun s =>
      (Tail.marked_estimates hn hR).marked.fullRow (Dihedral.invariants hn) s v) := by
  let B := Construction.standardMotion CornerRate.Kernel.heat_diagonal
  exact fun v => ShapeRate.expansion_of_arcs ((physicalHeat hn hR).arcs.realization B v)

set_option maxHeartbeats 1200000 in
theorem augment_heat (hn : 3 ≤ n) (hR : Regular n R) {b : ℝ} (hb : 0 < b)
    {t : Fin m → ℝ} (hi : Function.Injective t) (ht : ∀ i, t i ∈ Ioo 0 b)
    (hd : Detects (Dihedral.invariants hn)
      ((Tail.marked_estimates hn hR).marked.fullRow (Dihedral.invariants hn) ∘ t)) :
    ∃ u : Fin (m+4) → ℝ, Function.Injective u ∧ (∀ i, u i ∈ Ioo 0 b) ∧
      (∀ i, t i ∈ range u) ∧ ∀ α, Exponent n α → LocalConvexHeat n R u α := by
  obtain ⟨L,e,_,he,he',hs⟩ := (physical_cut_limits hn hR).scales
  have h₁ := four_obstruction _ _ t (fun i => (ht i).1) hd (physical_tiny hn hR) L he he'
  have h₂ : ∀ᶠ T in 𝓝[>] (0:ℝ), ∀ i, T < t i :=
    eventually_all.mpr fun i => (eventually_lt_nhds (ht i).1).filter_mono nhdsWithin_le_nhds
  have h₃ : ∀ᶠ T in 𝓝[>] (0:ℝ), 0 < T ∧ T < b := Ioo_mem_nhdsGT hb
  obtain ⟨T,hc,ho,hlt,hT,hb'⟩ := (hs.and (h₁.and (h₂.and h₃))).exists
  obtain ⟨u,hu,hpos,hsub,hfour⟩ := augment hi (fun i => ⟨hlt i,(ht i).2⟩) he he' hT hb'
  have het : e^2*T < T := mul_lt_of_lt_one_left hT (by nlinarith)
  have h := cut_local hn hR (Dihedral.invariants hn) t u he he' hT
    (fun i => het.trans (hlt i)) hsub hfour hc ho
  exact ⟨u,hu,hpos,hsub,fun _ => convex_of_cost hn hR _ u h⟩

end Polygon.HeatSample
