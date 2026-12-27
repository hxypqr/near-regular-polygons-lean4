import Mathlib

/-! A strict, finite Rayleigh bound survives perturbing every trial
vector independently, by compactness of the coefficient sphere. -/
noncomputable section
namespace Polygon.Capacity.Maximal
open Metric Filter Set Topology
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    {T : E →L[ℝ] H} {n : ℕ} {b : ℝ}

def Trial (T : E →L[ℝ] H) (b : ℝ) (v : Fin n → E) : Prop :=
  ∀ c : Fin n → ℝ, c ≠ 0 →
    ‖∑ i, c i • v i‖^2 < b * ‖T (∑ i, c i • v i)‖^2

theorem Trial.approx {v : Fin n → E} (h : Trial T b v)
    {w : ℕ → Fin n → E} (hw : Tendsto w atTop (𝓝 v)) :
    ∃ k, Trial T b (w k) := by
  let f (p : (Fin n → E) × (Fin n → ℝ)) := ∑ i, p.2 i • p.1 i
  have hf : Continuous f := by unfold f; fun_prop
  let U := {p | ‖f p‖^2 < b * ‖T (f p)‖^2}
  have ho : IsOpen U := isOpen_lt (hf.norm.pow 2)
    (continuous_const.mul ((T.continuous.comp hf).norm.pow 2))
  have hs : ({v} : Set (Fin n → E)) ×ˢ sphere (0 : Fin n → ℝ) 1 ⊆ U := by
    rintro ⟨x,c⟩ ⟨hx,hc⟩
    obtain rfl : x = v := hx
    exact h c (by rintro rfl; simp at hc)
  obtain ⟨A,B,hA,_,ha,hb,he⟩ := generalized_tube_lemma isCompact_singleton
    (isCompact_sphere _ _) ho hs
  obtain ⟨k,hk⟩ := (hw.eventually (hA.mem_nhds (ha (mem_singleton _)))).exists
  refine ⟨k,?_⟩
  intro c hc
  have hp := norm_pos_iff.mpr hc
  let a := ‖c‖⁻¹
  have ha' : 0 < a := inv_pos.mpr hp
  have h₁ : a • c ∈ sphere (0 : Fin n → ℝ) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos ha']
    exact inv_mul_cancel₀ hp.ne'
  have hv := he (show (w k,a • c) ∈ A ×ˢ B from ⟨hk,hb h₁⟩)
  change ‖∑ i, (a • c) i • w k i‖^2 < b * ‖T (∑ i, (a • c) i • w k i)‖^2 at hv
  simp only [Pi.smul_apply,smul_eq_mul,mul_smul,← Finset.smul_sum,map_smul,norm_smul,
    mul_pow,Real.norm_eq_abs,sq_abs] at hv
  rw [mul_left_comm b] at hv
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos ha')).mp hv

end Polygon.Capacity.Maximal
