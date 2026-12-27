import Polygon.OrbitRouteClock

/-! # Uniform separation of sampled tip phases under marked motion -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis Unfolding
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body}
    {hn : 3 ≤ n} {hR : Regular n R} {h₅ : 5 ≤ n}
    {S : Shear.Selection n (canonical h₅).available (Fin m)}

omit [NeZero m] in
theorem ordered_clock_gap (P : Subdivision hn hR (∑ i, S.length i))
    (D : Fin k → Order n m (Fin m)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z in 𝓝 (0:space n), ∀ l (i j : Fin m), i < j →
      ∀ q : ℕ, q ≤ P.n + 2 →
      δ ≤ |(∑ u ∈ Finset.Ico i j, ((D l).legs h₅ S u).length z) - q * P.t| := by
  let U := Fin k × Fin m × Fin m × Fin (P.n+3)
  let f (u : U) (z : space n) :=
    (∑ i ∈ Finset.Ico u.2.1 u.2.2.1, ((D u.1).legs h₅ S i).length z) - u.2.2.2.val * P.t
  have hc (l : Fin k) (u : Finset (Fin m)) :
      ContinuousAt (fun z => ∑ i ∈ u, ((D l).legs h₅ S i).length z) 0 := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact continuousAt_const
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (((D l).legs h₅ S i).smooth hn).continuousAt.add ih
  have hf : ∀ u, ContinuousAt (f u) 0 := fun u => (hc u.1 _).sub continuousAt_const
  obtain ⟨δ,hδ,_,hu⟩ := finite_gap (Set.finite_univ (α:=U)) f hf 0
  refine ⟨δ,hδ,?_⟩
  filter_upwards [hu] with z hz l i j hij q hq
  by_contra! h
  have he := hz (l,i,j,⟨q,by omega⟩) (Set.mem_univ _) (by rw [sub_zero]; exact h)
  have ht : (P.n:ℝ) * P.t + P.t = ∑ u, ((D l).legs h₅ S u).length 0 := by
    rw [P.duration,←Equiv.sum_comp (D l).lab S.length]
    exact Finset.sum_congr rfl fun i _ => ((D l).isCopy h₅ S i).length h₅ |>.symm
  apply mesh_aperiodic ((D l).independent_length h₅ S) ht (Finset.Ico i j)
    ⟨i,Finset.mem_Ico.mpr ⟨le_rfl,hij⟩⟩ ⟨j,fun hj => (lt_irrefl j) (Finset.mem_Ico.mp hj).2⟩ q
  exact sub_eq_zero.mp he

namespace SampledCycle
variable {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P}
    {a : Fin m → Fin n} {s : Fin m → StringPath Y}

theorem period_count (c : SampledCycle a s) {i j : Fin m} (hij : i < j) :
    ∃ q : ℕ, 1 ≤ q ∧ q ≤ P.n+1 ∧
      (∑ l ∈ Finset.Ico i j, (s l).time (a l) (a (l+1))) =
        q * P.t - ((s j).entry (a j) - (s i).entry (a i)) := by
  let f := fun l => (s l).r + 1
  let u := Finset.Ico i j
  refine ⟨∑ l ∈ u, f l,?_,?_,?_⟩
  · exact Finset.sum_pos (fun l _ => Nat.succ_pos _) ⟨i,Finset.mem_Ico.mpr ⟨le_rfl,hij⟩⟩
  · rw [←c.size]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ u)
  · rw [Nat.cast_sum,Finset.sum_mul,←interval_step (fun l => (s l).entry (a l)) hij,
      ←Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    simp only [StringPath.time,f,Nat.cast_add,Nat.cast_one]
    linarith [c.corner l]

end SampledCycle
end Polygon.Transfer.NormalForm.Sectors
