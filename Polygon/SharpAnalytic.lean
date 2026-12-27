import Polygon.OrbitFactorQuotient

/-! # The degree obstruction for a cyclic analytic germ

Averaging a polynomial on the orbit of a unit vector eliminates all nonzero
weights below the group order. The real-linear forms in the polynomial
recursion contribute weights +1 and −1. The Taylor estimate only needs
invariance of the germ under a single rotation. -/

noncomputable section
namespace Polygon.Sharp
open Finset Filter Topology Asymptotics
open scoped ComplexConjugate

variable {n d k l : ℕ} {ζ z : ℂ} {f : ℂ → ℝ}

private def orbitSum (ζ : ℂ) (n k l : ℕ) (f : ℂ → ℝ) (z : ℂ) : ℂ :=
  ∑ i ∈ range n, (ζ^i*z)^k * (conj (ζ^i*z))^l * (f (ζ^i*z) : ℂ)

private theorem linear_split (L : ℂ →ₗ[ℝ] ℝ) :
    ∃ a b : ℂ, ∀ x : ℂ, (L x : ℂ) = a*x + b*conj x := by
  refine ⟨((L 1:ℂ) - (L Complex.I:ℂ)*Complex.I)/2,
    ((L 1:ℂ) + (L Complex.I:ℂ)*Complex.I)/2,fun x => ?_⟩
  have hx : x.re • (1:ℂ) + x.im • Complex.I = x := by
    rw [Complex.real_smul,mul_one,Complex.real_smul,Complex.re_add_im]
  have he := congrArg L hx.symm
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul] at he
  rw [he,Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
  have hc : conj x = (x.re:ℂ) - (x.im:ℂ)*Complex.I := by
    simpa [sub_eq_add_neg] using (Complex.re_add_im (conj x)).symm
  rw [hc]
  conv_rhs => lhs; rhs; rw [← Complex.re_add_im x]
  ring_nf
  simp only [Complex.I_sq]
  ring

private theorem const_sum (hζ : IsPrimitiveRoot ζ n) (hz : ‖z‖ = 1)
    (hk : k < n) (hl : l < n) (c : ℝ) :
    orbitSum ζ n k l (fun _ => c) z = orbitSum ζ n k l (fun _ => c) 1 := by
  have h (w : ℂ) : orbitSum ζ n k l (fun _ => c) w =
      (w^k * (conj w)^l * c) * ∑ i ∈ range n, (ζ^k * (conj ζ)^l)^i := by
    rw [orbitSum,mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [map_mul,map_pow,mul_pow,mul_pow,mul_pow,pow_right_comm ζ i k,
      pow_right_comm (conj ζ) i l]
    ring
  rw [h,h]
  by_cases he : k = l
  · subst l
    rw [← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq,hz]
    simp
  have hne : ζ^k * (conj ζ)^l ≠ 1 := by
    intro heq
    have hunit : conj ζ * ζ = 1 := by
      rw [Complex.conj_mul',hζ.norm'_eq_one (by omega)]
      simp
    have ha := congrArg (· * ζ^l) heq
    rw [mul_assoc,← mul_pow,hunit,one_pow,mul_one,one_mul] at ha
    exact he (hζ.pow_inj hk hl ha)
  have hp : (ζ^k * (conj ζ)^l)^n = 1 := by
    rw [mul_pow,pow_right_comm ζ k n,pow_right_comm (conj ζ) l n,← map_pow,hζ.pow_eq_one]
    simp
  rw [geom_sum_eq hne,hp,sub_self,zero_div,mul_zero,mul_zero]

private theorem sum_mul_form (ζ : ℂ) (n k l : ℕ) (L : ℂ →ₗ[ℝ] ℝ)
    (f : ℂ → ℝ) (a b : ℂ) (ha : ∀ x : ℂ, (L x : ℂ) = a*x + b*conj x) (w : ℂ) :
    orbitSum ζ n k l (fun x => L x * f x) w =
    a * orbitSum ζ n (k+1) l f w + b * orbitSum ζ n k (l+1) f w := by
  simp only [orbitSum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Complex.ofReal_mul,ha,pow_succ,pow_succ]
  ring

private theorem average (hζ : IsPrimitiveRoot ζ n) (hz : ‖z‖ = 1)
    (hf : Grid.Degree d f) :
    ∀ k l, d + k + l < n → orbitSum ζ n k l f z = orbitSum ζ n k l f 1 := by
  induction hf with
  | const d c => exact fun k l hd => const_sum hζ hz (by omega) (by omega) c
  | @add d f g _ _ i j =>
    intro k l hd
    have h (w : ℂ) : orbitSum ζ n k l (fun x => f x + g x) w =
        orbitSum ζ n k l f w + orbitSum ζ n k l g w := by
      simp only [orbitSum,Complex.ofReal_add,mul_add,sum_add_distrib]
    rw [h,h,i k l hd,j k l hd]
  | @scale d f r _ i =>
    intro k l hd
    have h (w : ℂ) : orbitSum ζ n k l (fun x => r * f x) w =
        (r:ℂ) * orbitSum ζ n k l f w := by
      rw [orbitSum,orbitSum,mul_sum]
      refine sum_congr rfl (fun j _ => ?_)
      rw [Complex.ofReal_mul,mul_left_comm]
    rw [h,h,i k l hd]
  | @mul d f L _ i =>
    intro k l hd
    obtain ⟨a,b,ha⟩ := linear_split L
    rw [sum_mul_form ζ n k l L f a b ha,sum_mul_form ζ n k l L f a b ha,
      i (k+1) l (by omega),i k (l+1) (by omega)]

/-- Cyclic invariance forces every polynomial of degree below the order
of the rotation to be constant on the unit circle. -/
theorem unit_value (hζ : IsPrimitiveRoot ζ n) (hz : ‖z‖ = 1)
    (hf : Grid.Degree d f) (hd : d < n) (hrot : ∀ x, f (ζ*x) = f x) : f z = f 1 := by
  have h (w : ℂ) : orbitSum ζ n 0 0 f w = (n:ℂ) * f w := by
    have he (j : ℕ) : f (ζ^j*w) = f w := by
      induction j with
      | zero => simp
      | succ j ih => rw [pow_succ',mul_assoc,hrot,ih]
    simp [orbitSum,he,nsmul_eq_mul]
  have ha := average hζ hz hf 0 0 (by omega)
  rw [h,h] at ha
  exact Complex.ofReal_injective (mul_left_cancel₀ (by exact_mod_cast (show n ≠ 0 by omega) :
    (n:ℂ) ≠ 0) ha)

theorem diag_equal (hζ : IsPrimitiveRoot ζ n) (hz : ‖z‖ = 1)
    {P : FormalMultilinearSeries ℝ ℂ ℝ} (hf : HasFPowerSeriesAt f P 0)
    (hrot : ∀ᶠ a in 𝓝 (0:ℂ), f (ζ*a) = f a) (hd : d < n) :
    P d (fun _ => z) = P d (fun _ => 1) := by
  let L := ContinuousLinearMap.mul ℝ ℂ ζ
  have ha : HasFPowerSeriesAt f P (L 0) := by rw [map_zero];exact hf
  apply unit_value hζ hz (OrbitFactor.diagonal_degree (P d)) hd
  intro x
  exact OrbitFactor.diag_unique (ha.compContinuousLinearMap (u:=L) (x:=0)) hf hrot d x

theorem analytic_bound {f : ℂ → ℝ} {n : ℕ} (_hn : 3 ≤ n) {ζ z : ℂ}
    (hζ : IsPrimitiveRoot ζ n) (hz : ‖z‖ = 1) (hf : AnalyticAt ℝ f 0)
    (hrot : ∀ᶠ a in 𝓝 (0:ℂ), f (ζ*a) = f a) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in 𝓝[>] (0:ℝ), |f (s • (1:ℂ)) - f (s • z)| ≤ C*s^n := by
  obtain ⟨P,hP⟩ := hf
  obtain ⟨C,hC,hc⟩ := (hP.isBigO_sub_partialSum_pow n).exists_pos
  have ht (w : ℂ) : Tendsto (fun s : ℝ => s • w) (𝓝[>] 0) (𝓝 0) := by
    have h := (show Continuous (fun s : ℝ => s • w) by fun_prop).tendsto 0
    rw [zero_smul] at h
    exact h.mono_left nhdsWithin_le_nhds
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [(ht 1).eventually hc.bound,(ht z).eventually hc.bound,self_mem_nhdsWithin]
    with s h₁ h₂ hs
  change 0 < s at hs
  have he : P.partialSum n (s • z) = P.partialSum n (s • (1:ℂ)) := by
    refine sum_congr rfl (fun i hi => ?_)
    rw [(P i).map_smul_univ (fun _ => s) (fun _ => z),
      (P i).map_smul_univ (fun _ => s) (fun _ => (1:ℂ)),
      diag_equal hζ hz hP hrot (mem_range.mp hi)]
  simp only [zero_add,he,norm_smul,norm_one,hz,mul_one,Real.norm_eq_abs,abs_of_pos hs,
    abs_of_pos (pow_pos hs n)] at h₁ h₂
  exact (abs_sub_le _ (P.partialSum n (s • (1:ℂ))) _).trans (by
    rw [abs_sub_comm _ (f (s • z))]
    linarith)

end Polygon.Sharp

