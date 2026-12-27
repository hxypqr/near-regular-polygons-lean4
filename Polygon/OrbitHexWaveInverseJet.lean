import Polygon.OrbitHexWaveNonstationary

/-! Derivatives of the inverse phase derivative follow from a lower
bound and unscaled bounds on the phase derivatives. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real Filter Topology MeasureTheory Finset
open scoped ContDiff

variable {r g : ℝ → ℂ} {n : ℕ} {D R C : ℝ} {x : ℝ}

def growth (n : ℕ) (C D : ℝ) := 1 + 2^n * C * D

lemma growth_ge (n : ℕ) (hC : 0 ≤ C) (hD : 0 ≤ D) : 1 ≤ growth n C D :=
  le_add_of_nonneg_right (by positivity)

lemma inverse_sum (k : ℕ) (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g)
    (he : r * g =ᶠ[𝓝 x] fun _ => 1) :
    ‖iteratedDeriv (k+1) r x‖ * ‖g x‖ ≤
      ∑ i ∈ range (k+1), ((k+1).choose i : ℝ) * ‖iteratedDeriv i r x‖ *
        ‖iteratedDeriv (k+1-i) g x‖ := by
  have hv := he.iteratedDeriv_eq (k+1)
  rw [iteratedDeriv_mul (hr.of_le (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt)
    (hg.of_le (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt),
    iteratedDeriv_const,if_neg (Nat.succ_ne_zero _),sum_range_succ] at hv
  simp only [Nat.choose_self,Nat.cast_one,one_mul,Nat.sub_self,iteratedDeriv_zero] at hv
  rw [← norm_mul,eq_neg_of_add_eq_zero_right hv,norm_neg]
  simpa only [norm_mul,Complex.norm_natCast] using
    norm_sum_le (range (k+1)) (fun i => ((k+1).choose i : ℂ) * iteratedDeriv i r x *
      iteratedDeriv (k+1-i) g x)

lemma inverse_control (hr : ContDiff ℝ ∞ r) (hg : ContDiff ℝ ∞ g)
    (he : r * g =ᶠ[𝓝 x] fun _ => 1) (hD : 0 < D) (hR : 1 ≤ R) (hC : 0 ≤ C)
    (hgap : 1 ≤ ‖g x‖ * (D*R))
    (hc : ∀ i, 1 ≤ i → i ≤ n → ‖iteratedDeriv i g x‖ ≤ C)
    (k : ℕ) (hk : k ≤ n) :
    ‖iteratedDeriv k r x‖ ≤ D*R * (growth n C D * R)^k := by
  have hR' : 0 < R := zero_lt_one.trans_le hR
  have hM := growth_ge n hC hD.le
  have hs (t : ℝ) (ht : 0 ≤ t) : t ≤ t * ‖g x‖ * (D*R) := by
    rw [mul_assoc]
    exact le_mul_of_one_le_right ht hgap
  induction k using Nat.strong_induction_on with
  | h k ih =>
    rcases k with _|k
    · rw [iteratedDeriv_zero,pow_zero,mul_one]
      refine (hs _ (norm_nonneg _)).trans (le_of_eq ?_)
      rw [← norm_mul,show r x * g x = 1 from he.self_of_nhds,norm_one,one_mul]
    let M := growth n C D
    let L := D*R * (M*R)^k
    have hm : 1 ≤ M*R := one_le_mul_of_one_le_of_one_le hM hR
    have hL : 0 ≤ L := mul_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hm) _)
    have hx : (∑ i ∈ range (k+1), ((k+1).choose i : ℝ)) ≤ 2^n := by
      have hh : (∑ i ∈ range (k+1+1), ((k+1).choose i : ℝ)) = 2^(k+1) := by
        exact_mod_cast Nat.sum_range_choose (k+1)
      rw [sum_range_succ] at hh
      exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans
        (hh.le.trans (pow_le_pow_right₀ (by norm_num) hk))
    have hb : ‖iteratedDeriv (k+1) r x‖ * ‖g x‖ ≤ 2^n * L * C := by
      refine (inverse_sum k hr hg he).trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hx hL) hC)
      rw [sum_mul,sum_mul]
      refine sum_le_sum (fun i hi => ?_)
      have hi' := mem_range.mp hi
      have hi'' : ‖iteratedDeriv i r x‖ ≤ L :=
        (ih i hi' (by omega)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hm (by omega)) (by positivity))
      exact mul_le_mul (mul_le_mul_of_nonneg_left hi'' (Nat.cast_nonneg _))
        (hc _ (by omega) (by omega)) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hL)
    refine (hs _ (norm_nonneg _)).trans
      ((mul_le_mul_of_nonneg_right hb (by positivity : 0 ≤ D*R)).trans ?_)
    calc
      _ = L * ((2^n * C * D) * R) := by ring
      _ ≤ L * (M * R) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hR'.le) hL
      _ = _ := by unfold L M; rw [pow_succ (growth n C D * R) k]; ring

end Polygon.Hexagon.Packet.Strict
