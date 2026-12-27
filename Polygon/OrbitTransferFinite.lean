import Polygon.HeatSpan
import Polygon.WaveMirror

/-! Separating the finitely many distinct eigenvalues below a single gap.
There are no noncrossing or simplicity assumptions on the individual eigenvalues. -/

noncomputable section
namespace Polygon
namespace Transfer
open HeatSpan Wave Real Filter Topology Finset Module

def packet (v : ℝ → ℕ → ℝ) (k : ℕ) (b t : ℝ) : ℝ :=
  exp (-(b*t)) * poly (v b) (k+1) t

lemma faster (v : ℝ → ℕ → ℝ) (k : ℕ) {b c : ℝ} (hc : b < c) :
    Tendsto (fun t => exp (b*t) * packet v k c t) atTop (𝓝 0) := by
  have hs : Tendsto (fun t => ∑ j ∈ range (k+1),
      exp (-((c-b)*t)) * t^j * v c j) atTop (𝓝 (∑ _j ∈ range (k+1), (0:ℝ))) := by
    apply tendsto_finsetSum
    intro j _
    simpa only [zero_mul] using (exp_power _ (sub_pos.mpr hc) j).mul_const (v c j)
  simp only [sum_const_zero] at hs
  apply hs.congr'
  filter_upwards with t
  simp only [packet,poly,smul_eq_mul,mul_sum,← mul_assoc,← Real.exp_add,
    show b*t + -(c*t) = -((c-b)*t) by ring]

theorem separate (s : Finset ℝ) (k : ℕ) (v : ℝ → ℕ → ℝ)
    (h : ∀ b ∈ s, Tendsto (fun t => exp (b*t) * ∑ c ∈ s, packet v k c t)
      atTop (𝓝 0)) : ∀ b ∈ s, ∀ j ≤ k, v b j = 0 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : s.Nonempty
    · let b := s.min' hs
      have hb : b ∈ s := s.min'_mem hs
      have hx : Tendsto (fun t => ∑ c ∈ s.erase b, exp (b*t) * packet v k c t)
          atTop (𝓝 0) := by
        rw [← sum_const_zero (s := s.erase b)]
        apply tendsto_finsetSum
        intro c hc
        exact faster v k (lt_of_le_of_ne (s.min'_le _ (mem_erase.mp hc).2)
          (mem_erase.mp hc).1.symm)
      have hz : ∀ j ≤ k, v b j = 0 := by
        intro j hj
        apply poly_mem (⊥ : Submodule ℝ ℝ) (by simp) (v b) (k+1)
          (fun _ => 0) (Eventually.of_forall fun _ => Submodule.zero_mem _) _ j
          (Nat.lt_succ_of_le hj)
        have ht := hx.sub (h b hb)
        rw [sub_zero] at ht
        apply ht.congr'
        filter_upwards with t
        rw [← mul_sum, ← add_sum_erase s (fun c => packet v k c t) hb,
          mul_add, show exp (b*t) * packet v k b t = poly (v b) (k+1) t by
            rw [packet,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]]
        abel
      have hw : ∀ t, packet v k b t = 0 := by
        intro t
        rw [packet,poly,sum_eq_zero (fun j hj => by
          rw [hz j (Nat.le_of_lt_succ (mem_range.mp hj)),smul_zero]),mul_zero]
      intro c hc
      by_cases hcb : c = b
      · exact hcb.symm ▸ hz
      apply ih (s.erase b) (erase_ssubset hb) _ c (mem_erase.mpr ⟨hcb,hc⟩)
      intro r hr
      apply (h r (mem_of_mem_erase hr)).congr'
      filter_upwards with t
      rw [← add_sum_erase s (fun c => packet v k c t) hb,hw,zero_add]
    · simp [not_nonempty_iff_eq_empty.mp hs]

end Transfer
end Polygon
