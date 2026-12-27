import Polygon.OrbitSquareDimensionRing
import Polygon.OrbitSquareDimensionSlice
import Polygon.OrbitTriangleDimensionCompare

/-! # Invariant polynomials on the actual marked square -/

noncomputable section
namespace Polygon
namespace OrbitFactor.Quad
open Module OrbitMetric OrbitMark DihedralGroup

def coord (i : Fin 5) (x : Slice) := chart.symm x i

def generators : Fin 7 → Slice → ℝ :=
  seven (coord 0) (coord 1) (coord 2) (coord 3) (coord 4)

lemma generators_chart (i : Fin 7) (t : Params) :
    generators i (chart t) =
      ![t 0,(t 3)^2+(t 4)^2,(t 1)^2,t 1*((t 3)^2-(t 4)^2),
        ((t 3)^2-(t 4)^2)^2,(t 2)^2,t 2*t 3*t 4] i := by
  fin_cases i <;> simp [generators,seven,coord]

lemma coord_poly (i : Fin 5) : coord i ∈ polys Slice :=
  Algebra.subset_adjoin ⟨(LinearMap.proj i).comp chart.symm.toLinearMap,rfl⟩

lemma generators_poly (i : Fin 7) : generators i ∈ polys Slice := by
  let S := polys Slice
  have h₁ := S.pow_mem (coord_poly 3) 2
  have h₂ := S.pow_mem (coord_poly 4) 2
  have h₃ := S.sub_mem h₁ h₂
  fin_cases i
  · exact coord_poly 0
  · exact S.add_mem h₁ h₂
  · exact S.pow_mem (coord_poly 1) 2
  · exact S.mul_mem (coord_poly 1) h₃
  · exact S.pow_mem h₃ 2
  · exact S.pow_mem (coord_poly 2) 2
  · exact S.mul_mem (S.mul_mem (coord_poly 2) (coord_poly 3)) (coord_poly 4)

lemma generated_linear : polys Slice ≤
    Algebra.adjoin ℝ ({coord 3,coord 2,coord 4,coord 1,coord 0} : Set (Slice → ℝ)) := by
  let S := Algebra.adjoin ℝ ({coord 3,coord 2,coord 4,coord 1,coord 0} : Set (Slice → ℝ))
  have hm (i : Fin 5) : coord i ∈ S := by
    apply Algebra.subset_adjoin
    fin_cases i <;> simp
  apply Algebra.adjoin_le
  rintro _ ⟨L,rfl⟩
  have h : (⇑L : Slice → ℝ) = ∑ i, L (chart (Pi.single i 1)) • coord i := by
    funext x
    have hr : ∑ i, chart.symm x i • Pi.single i (1 : ℝ) = chart.symm x := by
      ext j
      simp [Finset.sum_apply,Pi.single_apply]
    simpa only [Finset.sum_apply,Pi.smul_apply,coord,map_sum,map_smul,smul_eq_mul,
      chart.apply_symm_apply,mul_comm] using (congrArg (fun t => L (chart t)) hr).symm
  change (⇑L : Slice → ℝ) ∈ S
  rw [h]
  exact S.sum_mem fun i _ => S.smul_mem (hm i) _

lemma twisted (i : Fin 5) (x : Slice) :
    coord i (action 4 (sr 2) x) = flipU (chart.symm x) i ∧
    coord i (action 4 (sr 0) x) = flipV (chart.symm x) i ∧
    coord i (action 4 (sr 1) x) = exchange (chart.symm x) i := by
  obtain ⟨t,rfl⟩ := chart.surjective x
  simp only [coord,← chart_flipU,← chart_flipV,← chart_exchange,chart.symm_apply_apply,and_self]

theorem generates (f : Slice → ℝ) (hf : f ∈ polys Slice)
    (h : ∀ g x, f (action 4 g x) = f x) :
    f ∈ Algebra.adjoin ℝ (Set.range generators) :=
  invariant_generated (coord 0) (coord 1) (coord 2) (coord 3) (coord 4)
    (action 4 (sr 2)) (action 4 (sr 0)) (action 4 (sr 1))
    (fun t => (twisted 3 t).1) (fun t => (twisted 2 t).1)
    (fun t => (twisted 4 t).1) (fun t => (twisted 1 t).1) (fun t => (twisted 0 t).1)
    (fun t => (twisted 4 t).2.1) (fun t => (twisted 2 t).2.1)
    (fun t => (twisted 3 t).2.1) (fun t => (twisted 1 t).2.1) (fun t => (twisted 0 t).2.1)
    (fun t => (twisted 1 t).2.2) (fun t => (twisted 3 t).2.2)
    (fun t => (twisted 4 t).2.2) (fun t => (twisted 2 t).2.2) (fun t => (twisted 0 t).2.2)
    (generated_linear hf) (h _) (h _) (h _)

set_option maxHeartbeats 600000 in
theorem invariant (i : Fin 7) (g : DihedralGroup 4) : fixed (action 4 g) (generators i) := by
  have hU : fixed (action 4 (sr 2)) (generators i) := by
    intro x
    obtain ⟨t,rfl⟩ := chart.surjective x
    rw [← chart_flipU,generators_chart,generators_chart]
    fin_cases i <;> simp [flipU]
  have hV : fixed (action 4 (sr 0)) (generators i) := by
    intro x
    obtain ⟨t,rfl⟩ := chart.surjective x
    rw [← chart_flipV,generators_chart,generators_chart]
    fin_cases i <;> simp [flipV]
  have hE : fixed (action 4 (sr 1)) (generators i) := by
    intro x
    obtain ⟨t,rfl⟩ := chart.surjective x
    rw [← chart_exchange,generators_chart,generators_chart]
    fin_cases i <;> simp [exchange] <;> ring
  have hmul {a b : DihedralGroup 4} (ha : fixed (action 4 a) (generators i))
      (hb : fixed (action 4 b) (generators i)) :
      fixed (action 4 (a*b)) (generators i) := by
    intro x
    rw [map_mul]
    exact (ha _).trans (hb x)
  have hz : ∀ k : ZMod 4, k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by decide
  cases g with
  | r k =>
    rcases hz k with rfl|rfl|rfl|rfl
    · rw [show r (0 : ZMod 4) = sr 0 * sr 0 by decide]
      exact hmul hV hV
    · rw [show r (1 : ZMod 4) = sr 0 * sr 1 by decide]
      exact hmul hV hE
    · rw [show r (2 : ZMod 4) = sr 0 * sr 2 by decide]
      exact hmul hV hU
    · rw [show r (3 : ZMod 4) = sr 1 * sr 0 by decide]
      exact hmul hE hV
  | sr k =>
    rcases hz k with rfl|rfl|rfl|rfl
    · exact hV
    · exact hE
    · exact hU
    · rw [show sr (3 : ZMod 4) = sr 2 * sr 1 * sr 2 by decide]
      exact hmul (hmul hU hE) hU

theorem adjoin_eq {ι : Type} [Fintype ι] (A : Invariants 4 ι) :
    Algebra.adjoin ℝ (Set.range A.p) = Algebra.adjoin ℝ (Set.range generators) := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact generates _ (A.generates.1 i) (A.invariant i)
  · apply Algebra.adjoin_le
    rintro _ ⟨i,rfl⟩
    exact A.generates.2 _ (generators_poly i) (invariant i)

theorem upper {ι : Type} [Fintype ι] (A : Invariants 4 ι) :
    finrank ℝ (Row ι) ≤ 7 :=
  (Tri.upper A.projection generators (adjoin_eq A)).trans_eq (Fintype.card_fin 7)

end OrbitFactor.Quad
end Polygon
