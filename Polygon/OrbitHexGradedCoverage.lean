import Polygon.OrbitHexGradedSpan
import Polygon.OrbitHexGradedRelations
import Polygon.WaveJet

/-! Coverage of every homogeneous coordinate row, for any minimal
invariant presentation on the actual hexagonal slice. -/
noncomputable section
namespace Polygon.Hexagon.Graded
open OrbitMark OrbitMetric OrbitFactor Dihedral Module Finset

variable {ι : Type} [Fintype ι] (A : Invariants 6 ι)

def coefficient {d : ℕ} (c : Var → ℂ) (u : Fin d → Var) := ∏ i, c (u i)

lemma power_expansion (ξ : Dual ℝ V) (d : ℕ) {c : Var → ℂ}
    (hc : ∀ x : V, (ξ x : ℂ) = ∑ i, c i * Y i x) :
    Wave.power d ξ = ∑ u : Fin d → Var, fun x =>
      (coefficient c u * monomial (List.ofFn u) x).re := by
  funext x
  have h := Fintype.prod_sum (κ:=fun _ : Fin d => Var) (fun _ j => c j * Y j x)
  simp only [prod_const,card_univ,Fintype.card_fin,← hc,prod_mul_distrib] at h
  have he := congrArg Complex.re h
  simpa only [Wave.power,Finset.sum_apply,Complex.re_sum,coefficient,monomial,List.map_ofFn,
    List.prod_ofFn,Function.comp_apply,← Complex.ofReal_pow,Complex.ofReal_re] using he

theorem projected_power (ξ : Dual ℝ V) (d : ℕ) {c : Var → ℂ}
    (hc : ∀ x : V, (ξ x : ℂ) = ∑ i, c i * Y i x) :
    A.presentationMap.project (Wave.power d ξ) =
      ∑ u : Fin d → Var, (coefficient c u).re • row A (List.ofFn u) := by
  rw [power_expansion ξ d hc,map_sum]
  exact sum_congr rfl fun u _ => weighted_row A _ _

theorem power_mem (i : Fin 6) (ξ : Dual ℝ V) :
    A.presentationMap.project (Wave.power (i.val+1) ξ) ∈
      Submodule.span ℝ (Set.range (col A i)) := by
  obtain ⟨c,hc⟩ := expansion ξ
  rw [projected_power A ξ _ hc]
  exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ _
    (row_mem A i (List.ofFn u) (List.length_ofFn))

lemma coordinate (j : ι) :
    A.presentationMap.project (fun x => coords A.p x j) = ContinuousLinearMap.proj j := by
  rw [A.presentationMap_project,LinearMap.comp_apply,reynolds_fixed (G:=D) (V:=V) _ ?_]
  · exact A.projection.linear (ContinuousLinearMap.proj j)
  · intro g x
    simp only [coords,A.invariant]

set_option maxHeartbeats 600000 in
theorem coverage {d : ι → ℕ} (hd : Grading A d) (i : Fin 6) (j : ι) (hj : d j = i.val+1) :
    ContinuousLinearMap.proj j ∈ Submodule.span ℝ (Set.range (col A i)) := by
  obtain ⟨P,_,hP⟩ := graded_expansion A d hd
  let M := (ContinuousLinearMap.proj j : Row ι).compContinuousMultilinearMap (P (i.val+1))
  have he : (fun x => M (fun _ => x)) = (fun x => coords A.p x j) := by
    funext x
    exact (hP _ x j).trans (if_pos hj.symm)
  by_contra hn
  obtain ⟨Λ,hΛ,hker⟩ := Submodule.exists_le_ker_of_notMem hn
  have hh : ∀ ξ, Wave.symbol (Λ.comp A.presentationMap.project) (i.val+1) ξ = 0 :=
    fun ξ => hker (power_mem A i ξ)
  have h := Wave.kill_diagonal (Λ.comp A.presentationMap.project) hh M
  rw [he,LinearMap.comp_apply,coordinate A] at h
  exact hΛ h

theorem grading :
    ∃ d : ι → ℕ, Grading A d ∧ (∀ j, d j ≤ 6) ∧
      ∀ i j, d j = i.val+1 → ContinuousLinearMap.proj j ∈ Submodule.span ℝ (Set.range (col A i)) := by
  obtain ⟨d,hd,hu⟩ := has_grading A
  exact ⟨d,hd,hu,coverage A hd⟩

theorem actual_grading (hn : 3 ≤ 6) :
    ∃ d : selected hn → ℕ, Grading (invariants hn) d ∧ (∀ j, d j ≤ 6) ∧
      ∀ i j, d j = i.val+1 → ContinuousLinearMap.proj j ∈
        Submodule.span ℝ (Set.range (col (invariants hn) i)) :=
  grading (invariants hn)

end Polygon.Hexagon.Graded

