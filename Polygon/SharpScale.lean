import Polygon.Basic

/-! # The degree obstruction to Hölder stability

An order-n upper bound on finitely many errors is incompatible with
a linear lower bound on the shape distance for any exponent above 1/n.
The discrepancy is the sup norm and can vanish on the chosen pair. -/
noncomputable section
namespace Polygon.Sharp
open Filter Topology

def error {ι : Type} [Fintype ι] (F : ι → Body → ℝ) (P Q : Body) :=
  ‖fun i => F i P - F i Q‖

theorem violates {n : ℕ} {ι : Type} [Fintype ι] {R : Body} {α c B : ℝ}
    {F : ι → Body → ℝ} {P Q : ℝ → Body}
    (hn : 0 < n) (hα : 1 / (n:ℝ) < α) (hc : 0 < c) (hB : 0 < B)
    (hp : Tendsto (fun s => gap (P s) R) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hq : Tendsto (fun s => gap (Q s) R) (𝓝[>] (0:ℝ)) (𝓝 0))
    (hg : ∀ᶠ s in 𝓝[>] (0:ℝ), NGon n (P s) ∧ NGon n (Q s) ∧ c*s ≤ gap (P s) (Q s))
    (hf : ∀ᶠ s in 𝓝[>] (0:ℝ), error F (P s) (Q s) ≤ B*s^n)
    {ε δ C : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hC : 0 < C) :
    ∃ P Q : Body, NGon n P ∧ NGon n Q ∧ gap P R < ε ∧ gap Q R < ε ∧
      error F P Q < δ ∧ C * (error F P Q)^α < gap P Q := by
  have hα' : 0 < α := lt_trans (by positivity) hα
  have ha : 0 < n*α - 1 := by
    rw [sub_pos,mul_comm]
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < n)).mp hα
  have hid : Tendsto (fun s => s) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have ht : Tendsto (fun s : ℝ => B * s^n) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow hn.ne',mul_zero] using (hid.pow n).const_mul B
  have hu : Tendsto (fun s : ℝ => C * B^α * s^(n*α-1)) (𝓝[>] 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 _ (Or.inr ha.le)).tendsto.comp hid
    simpa only [Real.zero_rpow ha.ne',mul_zero,Function.comp_apply] using h.const_mul (C * B^α)
  obtain ⟨s,⟨h₁,h₂,hs⟩,he,h₃,h₄,h₅,h₆,h₇⟩ := (hg.and (hf.and
    ((hp.eventually (eventually_lt_nhds hε)).and
      ((hq.eventually (eventually_lt_nhds hε)).and
        ((ht.eventually (eventually_lt_nhds hδ)).and
          ((hu.eventually (eventually_lt_nhds hc)).and self_mem_nhdsWithin)))))).exists
  change 0 < s at h₇
  refine ⟨P s,Q s,h₁,h₂,h₃,h₄,he.trans_lt h₅,lt_of_lt_of_le ?_ hs⟩
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) he hα'.le) hC.le) ?_
  rw [Real.mul_rpow hB.le (pow_nonneg h₇.le n), ← Real.rpow_natCast_mul h₇.le,← mul_assoc]
  have h := mul_lt_mul_of_pos_right h₆ h₇
  rw [Real.rpow_sub h₇,Real.rpow_one,mul_assoc,div_mul_cancel₀ _ h₇.ne'] at h
  exact h

end Polygon.Sharp
