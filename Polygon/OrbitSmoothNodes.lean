import Polygon.OrbitSmoothNewton

noncomputable section
namespace Polygon
namespace Transfer.Newton
open Real Filter Topology Finset Module MeasureTheory Metric
open scoped ContDiff

variable {A ι : Type} [TopologicalSpace A]

theorem interpolate (s : Finset ι) (z : ι → A → ℝ) (hz : ∀ i, Continuous (z i))
    (F : Family A) :
    ∃ (κ : Type) (_ : Fintype κ) (p : κ → ℕ) (c : κ → A → ℝ), (∀ i, Continuous (c i)) ∧
      ∀ i ∈ s, ∀ a, F.val 0 a (z i a) = ∑ j, c j a * (z i a)^(p j) := by
  classical
  induction s using Finset.induction_on generalizing F with
  | empty => exact ⟨Unit,inferInstance,fun _ => 0,fun _ _ => 0,fun _ => continuous_const,
      fun _ h => (notMem_empty _ h).elim⟩
  | @insert i s hi ih =>
    let G := F.next (z i) (hz i)
    obtain ⟨κ,hκ,p,c,hc,he⟩ := ih G
    let q : Option (κ ⊕ κ) → ℕ := fun i => Option.elim i 0 (Sum.elim (fun j => p j + 1) p)
    let w : Option (κ ⊕ κ) → A → ℝ := fun j a => j.elim
      (F.val 0 a (z i a)) (Sum.elim (fun k => c k a) (fun k => -(z i a * c k a)))
    refine ⟨_,inferInstance,q,w,?_,?_⟩
    · rintro (_|j|j)
      · exact (F.cont 0).comp (continuous_id.prodMk (hz i))
      · exact hc j
      · exact ((hz i).mul (hc j)).neg
    intro k hk a
    have hn : (z k a - z i a) * G.val 0 a (z k a) =
        (z k a - z i a) * ∑ j, c j a * (z k a)^(p j) := by
      rcases mem_insert.mp hk with rfl|h
      · rw [sub_self,zero_mul,zero_mul]
      · rw [he k h a]
    rw [F.step _ (hz i) a (z k a)]
    change _ + (_ - _) * G.val 0 a (z k a) = _
    rw [hn,Fintype.sum_option,Fintype.sum_sum_type]
    simp only [w,q,Option.elim_none,Option.elim_some,Sum.elim_inl,Sum.elim_inr,pow_zero,mul_one]
    rw [mul_sum,← sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro j _
    ring

theorem nodes (ι : Type) [Fintype ι] {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ∃ (κ : Type) (_ : Fintype κ) (p : κ → ℕ) (c : κ → (ι → ℝ) → ℝ), (∀ i, Continuous (c i)) ∧
      ∀ i (a : ι → ℝ), f (a i) = ∑ j, c j a * (a i)^(p j) := by
  obtain ⟨κ,hκ,p,c,hc,he⟩ := interpolate (univ : Finset ι) (fun i (a : ι → ℝ) => a i)
    (fun i => continuous_apply i) (initial hf)
  exact ⟨κ,hκ,p,c,hc,fun i a => by simpa [initial] using he i (mem_univ _) a⟩

end Transfer.Newton
end Polygon
