import Polygon.OrbitBandPrefix

/-! # Clearing real angular denominators at a target parameter

The same scalar works for all evaluations. A squared denominator makes
the clearing identity valid everywhere, even at zeros of the denominator
under the totalized inverse in Lean. Only the target must be regular.
-/
noncomputable section
namespace Polygon.Transfer
open Filter Set Topology Module OrbitMark OrbitFactor Wave

def ClearAt {X : Type*} (u : ℝ) (F : ℝ → X → ℝ) : Prop :=
  ∃ q : ℝ → ℝ, AnalyticOnNhd ℝ q univ ∧ q u ≠ 0 ∧
    ∀ x, AnalyticOnNhd ℝ (fun t => q t * F t x) univ

namespace ClearAt

variable {X Y ι : Type*} {u : ℝ} {F G : ℝ → X → ℝ}

theorem analytic (h : ∀ x, AnalyticOnNhd ℝ (fun t => F t x) univ) : ClearAt u F := by
  refine ⟨fun _ => 1,analyticOnNhd_const,one_ne_zero,fun x => ?_⟩
  simpa only [one_mul] using h x

theorem const (f : X → ℝ) : ClearAt u (fun _ => f) :=
  analytic fun _ => analyticOnNhd_const

theorem comp (h : ClearAt u F) (g : Y → X) : ClearAt u (fun t x => F t (g x)) := by
  obtain ⟨p,hp,hq,ha⟩ := h
  exact ⟨p,hp,hq,fun x => ha (g x)⟩

theorem mul (a : ClearAt u F) (b : ClearAt u G) :
    ClearAt u (fun t x => F t x * G t x) := by
  obtain ⟨p,hp,hp',fa⟩ := a
  obtain ⟨q,hq,hq',ga⟩ := b
  refine ⟨fun t => p t * q t,hp.mul hq,mul_ne_zero hp' hq',fun x => ?_⟩
  simp_rw [mul_mul_mul_comm (p _) (q _)]
  exact (fa x).mul (ga x)

theorem add (a : ClearAt u F) (b : ClearAt u G) :
    ClearAt u (fun t x => F t x + G t x) := by
  obtain ⟨p,hp,hp',fa⟩ := a
  obtain ⟨q,hq,hq',ga⟩ := b
  refine ⟨fun t => p t * q t,hp.mul hq,mul_ne_zero hp' hq',fun x => ?_⟩
  have e : (fun t => p t * q t * (F t x + G t x)) =
      fun t => p t * F t x * q t + p t * (q t * G t x) := by funext; ring
  rw [e]
  exact ((fa x).mul hq).add (hp.mul (ga x))

theorem neg (a : ClearAt u F) : ClearAt u (fun t x => -(F t x)) := by
  simpa only [neg_one_mul] using (const (u := u) (fun _ : X => (-1:ℝ))).mul a

theorem sub (a : ClearAt u F) (b : ClearAt u G) :
    ClearAt u (fun t x => F t x - G t x) := by
  simp_rw [sub_eq_add_neg]
  exact a.add b.neg

theorem pow (a : ClearAt u F) (n : ℕ) : ClearAt u (fun t x => F t x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero] using (const (u := u) (fun _ : X => (1:ℝ)))
  | succ n ih => simp_rw [pow_succ]; exact ih.mul a

theorem inv {q : ℝ → ℝ} (hq : AnalyticOnNhd ℝ q univ) (hu : q u ≠ 0) :
    ClearAt u (fun t (_ : X) => (q t)⁻¹) := by
  refine ⟨fun t => q t * q t,hq.mul hq,mul_ne_zero hu hu,fun x => ?_⟩
  have h : (fun t => q t * q t * (q t)⁻¹) = q := by
    funext t
    by_cases ht : q t = 0
    · simp [ht]
    rw [mul_assoc,mul_inv_cancel₀ ht,mul_one]
  rwa [h]

theorem sum (s : Finset ι) {f : ι → ℝ → X → ℝ} (h : ∀ i ∈ s, ClearAt u (f i)) :
    ClearAt u (fun t x => ∑ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact const _
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem prod (s : Finset ι) {f : ι → ℝ → X → ℝ} (h : ∀ i ∈ s, ClearAt u (f i)) :
    ClearAt u (fun t x => ∏ i ∈ s, f i t x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact const _
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

end ClearAt
end Polygon.Transfer
