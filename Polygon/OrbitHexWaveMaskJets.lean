import Polygon.OrbitHexWaveMask

/-! Uniform derivative bounds under scaling, translations and
multiplication of complementary angular cutoffs. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Strict
open Real MeasureTheory Metric Finset
open scoped ContDiff

structure Uniform (a : ℝ) (B : ℕ → ℝ) (f : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  small : ∀ t, f t ∈ Set.Icc (0:ℝ) 1
  large : ∀ n, 1 ≤ B n
  jets : ∀ n k, k ≤ n → ∀ t, ‖iteratedDeriv k f t‖ ≤ B n * (a⁻¹)^k

variable {a : ℝ} {B C : ℕ → ℝ} {f g : ℝ → ℝ}

lemma Uniform.compl (hf : Uniform a B f) : Uniform a B (fun x => 1 - f x) where
  smooth := contDiff_const.sub hf.smooth
  small t := ⟨sub_nonneg.mpr (hf.small t).2,sub_le_self _ (hf.small t).1⟩
  large := hf.large
  jets n k hk t := by
    cases k with
    | zero =>
      rw [iteratedDeriv_zero,pow_zero,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr (hf.small t).2)]
      exact (sub_le_self _ (hf.small t).1).trans (hf.large _)
    | succ k =>
      rw [iteratedDeriv_const_sub (by omega),iteratedDeriv_neg,norm_neg]
      exact hf.jets n _ hk t

lemma Uniform.mul (hf : Uniform a B f) (hg : Uniform a C g) (ha : 0 < a) :
    Uniform a (fun n => 2^n * B n * C n) (fun x => f x * g x) where
  smooth := hf.smooth.mul hg.smooth
  small t := ⟨mul_nonneg (hf.small _).1 (hg.small _).1,
    (mul_le_of_le_one_right (hf.small _).1 (hg.small _).2).trans (hf.small _).2⟩
  large n := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hf.large n)) (hg.large n)
  jets n k hk t := by
    rw [iteratedDeriv_fun_mul (hf.smooth.of_le (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt)
      (hg.smooth.of_le (WithTop.coe_le_coe.mpr le_top) |>.contDiffAt)]
    have hB : 0 < B n := zero_lt_one.trans_le (hf.large _)
    have hC : 0 < C n := zero_lt_one.trans_le (hg.large _)
    have hz : (∑ i ∈ range (k+1), (k.choose i:ℝ)) ≤ 2^n := by
      rw [← Nat.cast_sum,Nat.sum_range_choose]
      push_cast
      exact pow_le_pow_right₀ (by norm_num) hk
    refine (norm_sum_le _ _).trans ?_
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz hB.le) hC.le) (by positivity))
    rw [sum_mul,sum_mul,sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hu := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine (mul_le_mul
      (mul_le_mul_of_nonneg_left (hf.jets n i (hu.trans hk) t) (Nat.cast_nonneg _))
      (hg.jets n (k-i) (by omega) t) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
    calc
      _ = (k.choose i:ℝ) * B n * C n * ((a⁻¹)^i * (a⁻¹)^(k-i)) := by ring
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le hu]

def cap (ha : 0 < a) (c : ℝ) : ContDiffBump c := ⟨a,2*a,ha,by linarith⟩

lemma scaled_cap (ha : 0 < a) (c : ℝ) : ⇑(cap ha c) =
    fun x => cap one_pos 0 (a⁻¹ * (x-c)) := by
  funext x
  simp only [ContDiffBump.apply,cap,smul_eq_mul,sub_zero,inv_one,one_mul,mul_one,div_one]
  rw [mul_div_cancel_right₀ _ ha.ne']

lemma cap_jets : ∃ B : ℕ → ℝ, ∀ a : ℝ, ∀ ha : 0 < a, ∀ c : ℝ, Uniform a B (cap ha c) := by
  let b := cap one_pos 0
  have hu (k : ℕ) : HasCompactSupport (iteratedDeriv k (⇑b)) := by
    induction k with
    | zero => simpa using b.hasCompactSupport
    | succ k h => rw [iteratedDeriv_succ];exact h.deriv
  have hs : ContDiff ℝ ∞ (⇑b) := b.contDiff
  choose A hA using fun k => (hu k).exists_bound_of_continuous
    (hs.continuous_iteratedDeriv k (WithTop.coe_le_coe.mpr le_top))
  let B (n : ℕ) := 1 + ∑ i ∈ range (n+1), |A i|
  refine ⟨B,fun a ha c => ⟨(cap ha c).contDiff,
    fun t => ⟨(cap ha c).nonneg,(cap ha c).le_one⟩,
    fun n => le_add_of_nonneg_right (by positivity),?_⟩⟩
  intro n k hk x
  rw [scaled_cap ha c,iteratedDeriv_comp_sub_const k (fun t => b (a⁻¹*t)) c,
    iteratedDeriv_comp_const_smul (hs.of_le (WithTop.coe_le_coe.mpr le_top)),
    norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (a⁻¹)^k),mul_comm]
  have hm : A k ≤ B n := (le_abs_self _).trans
    ((single_le_sum (f:=fun i => |A i|) (fun i _ => abs_nonneg _)
      (mem_range.mpr (Nat.lt_succ_of_le hk))).trans (le_add_of_nonneg_left zero_le_one))
  exact mul_le_mul_of_nonneg_right ((hA k _).trans hm) (by positivity)

end Polygon.Hexagon.Packet.Strict
