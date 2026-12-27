import Polygon.BridgeGlobal

/-! Recover polynomial control of the individual traces by summing an
entire eigenspace before passing to either endpoint of the side. -/
noncomputable section
namespace Polygon.SideKernel
open Set Real Hinge Hinge.Tent Filter Topology MeasureTheory Clusters Capacity

variable {n : ℕ} [NeZero n] {Ω E V : Type} [MeasurableSpace Ω] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {R : Body}
    {D : Excursion μ (Chord.slope n) E} {P : Joint D V} {g : ℕ → Boundary R → ℝ}
    {f : Boundary R → ℝ} {F : Folding R g f} {q : ℝ → ℝ}

lemma Values.open_sum (data : Values P F q) (hq : Weight q)
    {t s : ℝ} (ht : 0 < t) (hs : 0 < s) (hs' : s ≤ 1/2) :
    Summable (fun j => boundaryTerm (eigen R) g t j (F.γ s)) := by
  obtain ⟨U,hU,hu⟩ := data s hs (by linarith)
  have hp := hq.pos _ hs hs'
  let B := exp 1 / (4*π) / q s
  have hb : 0 < B := by unfold B; positivity
  have h (j : ℕ) : (g j (F.γ s))^2 ≤ B * (1+eigen R j)^2 := by
    have hh : q s * (g j (F.γ s))^2 ≤ exp 1/(4*π)*(1+eigen R j)^2 := by
      refine le_of_tendsto (hu j) ?_
      filter_upwards [hU,self_mem_nhdsWithin] with r hr h₁
      exact quotient h₁ hr.majorant j
    unfold B
    rwa [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm]
  have hsum := heat_summable R (half_pos ht)
  apply Summable.of_nonneg_of_le (fun _ => by unfold boundaryTerm; positivity) _
    (hsum.mul_left (4*π*t^2*B*((2:ℕ).factorial:ℝ)/(t/2)^2*exp (t/2)))
  intro j
  unfold boundaryTerm
  refine (mul_le_mul_of_nonneg_left (h j) (by positivity)).trans ?_
  convert mul_le_mul_of_nonneg_left (heat_poly ht (eigen_nonneg R j) 2)
    (by positivity : 0 ≤ 4*π*t^2*B) using 1 <;> ring

lemma Values.closed_sum (data : Values P F q) (hq : Weight q)
    (hc : ∀ j, Continuous (g j)) {t b : ℝ} (ht : 0 < t)
    (hb : ∀ s, 0 < s → s ≤ 1/2 → F.profile t s ≤ b)
    (I : Finset ℕ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) (1/2)) :
    ∑ j ∈ I, boundaryTerm (eigen R) g t j (F.γ s) ≤ b := by
  have bound (r : ℝ) (hr : 0 < r) (hr' : r ≤ 1/2) :
      ∑ j ∈ I, boundaryTerm (eigen R) g t j (F.γ r) ≤ b :=
    le_trans ((data.open_sum hq ht hr hr').sum_le_tsum I
      (fun j _ => by unfold boundaryTerm; positivity)) (hb r hr hr')
  rcases hs.1.eq_or_lt with rfl|hs'
  · have hγ : Tendsto F.γ (𝓝[>] (0:ℝ)) (𝓝 (F.γ 0)) :=
      (F.cont.continuousWithinAt hs).mono_of_mem_nhdsWithin (Icc_mem_nhdsGT (by norm_num))
    have hh (j : ℕ) : Continuous (boundaryTerm (eigen R) g t j) :=
      continuous_const.mul ((hc j).pow 2)
    refine le_of_tendsto (tendsto_finsetSum I (fun j _ =>
      ((hh j).tendsto (F.γ 0)).comp hγ)) ?_
    filter_upwards [self_mem_nhdsWithin,Icc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/2)]
      with r hr hr'
    exact bound r hr hr'.2
  · exact bound s hs' hs.2

lemma Values.term (data : Values P F q) (hq : Weight q)
    (hc : ∀ j, Continuous (g j)) {t b : ℝ} (ht : 0 < t)
    (hb : ∀ s, 0 < s → s ≤ 1/2 → F.profile t s ≤ b) (j : ℕ) (x : Boundary R) :
    boundaryTerm (eigen R) g t j x ≤ b := by
  let Λ := level (eigen R) j
  obtain ⟨I,hI⟩ := level_indices (eigen_diverges R) Λ
  obtain ⟨U,hU⟩ := F.symmetry x Λ I hI
  have eq (y : Boundary R) :
      ∑ k ∈ I, boundaryTerm (eigen R) g t k y =
        4*π*t^2*exp (-t*Λ.val)*‖vector I g y‖^2 := by
    rw [vector_norm,Finset.mul_sum]
    exact Finset.sum_congr rfl fun k hk => by rw [boundaryTerm,(hI k).mp hk]
  have hsum := data.closed_sum hq hc ht hb I (F.range x)
  rw [eq,hU,U.norm_map,← eq] at hsum
  exact le_trans (Finset.single_le_sum (f := fun k => boundaryTerm (eigen R) g t k x)
    (fun _ _ => by unfold boundaryTerm; positivity) ((hI j).mpr rfl)) hsum

end Polygon.SideKernel
