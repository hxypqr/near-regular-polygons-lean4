import Polygon.SharpTruncateEnergy

/-! # Finite spectra under corner cuts -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Set
variable {P : Body} (D : Basis P P P) {c : Plane} {ν : ℝ}

lemma small_inverse {x y a : ℝ} (hx : 0 < x) (hy : 0 < y)
    (ha : x⁻¹ - y⁻¹ ≤ a) (hs : a < x⁻¹ / 2) (hp : 0 ≤ a) :
    y - x ≤ 2*x^2*a := by
  have hu : x⁻¹ / 2 < y⁻¹ := by linarith
  have hb : y ≤ 2*x := by
    field_simp at hu
    linarith
  have hv : y - x ≤ a * y * x := by
    field_simp at ha
    linarith
  exact hv.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb hp) hx.le).trans_eq (by ring))

lemma decay_limit (A : ℝ) (hν : 0 < ν) :
    Tendsto (fun s : ℝ => A * s^ν) (𝓝[>] 0) (𝓝 0) := by
  have hid : Tendsto (fun s => s) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (Real.continuousAt_rpow_const 0 _ (Or.inr hν.le)).tendsto.comp hid
  simpa only [Real.zero_rpow hν.ne',mul_zero,Function.comp_apply] using h.const_mul A

theorem eigen_bound (hd : Decay D c ν) (hν : 0 < ν) (j : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Body, Cut P K c h →
      |eigen P j - eigen K j| ≤ A*h^(2*ν) := by
  obtain ⟨B,hB,hb⟩ := inverse_bound D hd j
  have hp := eigen_pos P j
  refine ⟨2*(eigen P j)^2*B, by positivity, ?_⟩
  filter_upwards [hb, (decay_limit B (by positivity : 0 < 2*ν)).eventually
    (eventually_lt_nhds (by positivity : 0 < (eigen P j)⁻¹ / 2)), self_mem_nhdsWithin]
    with h hm hs hh K hK
  change 0 < h at hh
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
    (eigen_mono hK.1 j (Trials.exists_admissible _ _))), mul_assoc _ B]
  exact small_inverse hp (eigen_pos K j) (hm K hK) hs (by positivity)

theorem finite_bound (hd : Decay D c ν) (hν : 0 < ν) (J : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ h : ℝ in 𝓝[>] 0, ∀ K : Body, Cut P K c h →
      Matches P K J (A*h^(2*ν)) := by
  choose B hB hb using eigen_bound D hd hν
  let S := Finset.range J
  have hs : 0 ≤ ∑ j ∈ S, B j := Finset.sum_nonneg fun j _ => hB j
  refine ⟨(∑ j ∈ S, B j)+1, by positivity, ?_⟩
  filter_upwards [S.eventually_all.mpr (fun j _ => hb j), self_mem_nhdsWithin]
    with h hm hh K hK j hj
  change 0 < h at hh
  have hj' : j ∈ S := Finset.mem_range.mpr hj
  exact (hm j hj' K hK).trans (mul_le_mul_of_nonneg_right
    ((Finset.single_le_sum (f:=B) (fun k _ => hB k) hj').trans
      (le_add_of_nonneg_right zero_le_one)) (by positivity))

theorem finite_obstruction (hd : Decay D c ν) (hν : 0 < ν) (J : ℕ)
    {α b δ C : ℝ} (hα : 1/(2*ν) < α) (hb : 0 < b) (hδ : 0 < δ) (_hC : 0 < C)
    (hcut : ∀ᶠ h : ℝ in 𝓝[>] 0, ∃ K : Body, Cut P K c h ∧ b*h ≤ gap P K) :
    ∃ (K : Body) (d : ℝ), K.pts ⊆ P.pts ∧ 0 < d ∧ d < δ ∧ Matches P K J d ∧
      C * d^α < gap P K := by
  obtain ⟨B,hB,hF⟩ := finite_bound D hd hν J
  have ha : 0 < 2*ν*α - 1 := by
    rw [sub_pos,mul_comm]
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < 2*ν)).mp hα
  obtain ⟨s,⟨K,hK,hg⟩,he,h₁,h₂,hs⟩ := (hcut.and (hF.and
    (((decay_limit B (by positivity : 0 < 2*ν)).eventually (eventually_lt_nhds hδ)).and
      (((decay_limit (C * B^α) ha).eventually (eventually_lt_nhds hb)).and
        self_mem_nhdsWithin)))).exists
  change 0 < s at hs
  refine ⟨K,B*s^(2*ν),hK.1,by positivity,h₁,he K hK,lt_of_lt_of_le ?_ hg⟩
  rw [Real.mul_rpow hB.le (Real.rpow_nonneg hs.le _), ← Real.rpow_mul hs.le, ← mul_assoc]
  have h := mul_lt_mul_of_pos_right h₂ hs
  rw [Real.rpow_sub hs,Real.rpow_one,mul_assoc,div_mul_cancel₀ _ hs.ne'] at h
  exact h

end Polygon.Sharp.Truncate
