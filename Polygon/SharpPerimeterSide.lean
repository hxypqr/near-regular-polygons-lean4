import Polygon.TailArcPerimeter

/-! # A half-power expansion of the norm of a perturbed side -/
noncomputable section
namespace Polygon.Sharp.Perimeter
open Filter Topology Finset Real
open scoped ContDiff ComplexConjugate

def falling (n : ℕ) : ℝ := ∏ j ∈ range n, (1/2 - (j:ℝ))

def root (u : ℂ) (s : ℝ) : ℂ := (1 + (s:ℂ)*u) ^ ((1/2:ℝ):ℂ)

lemma near_one (u : ℂ) : ∀ᶠ s : ℝ in 𝓝 0, 1 + (s:ℂ)*u ∈ Complex.slitPlane :=
  (show Continuous (fun s : ℝ => 1 + (s:ℂ)*u) by fun_prop).continuousAt.eventually
    (Complex.isOpen_slitPlane.mem_nhds (by simp [Complex.one_mem_slitPlane]))

lemma root_smooth (u : ℂ) (k : ℕ) : ContDiffAt ℝ k (root u) 0 := by
  have hc : AnalyticAt ℂ (fun z : ℂ => (1+z*u)^((1/2:ℝ):ℂ)) 0 :=
    (analyticAt_const.add (analyticAt_id.mul analyticAt_const)).cpow analyticAt_const
      (by simp [Complex.one_mem_slitPlane])
  have he := hc.contDiffAt (n:=k)
  have hh : ContDiffAt ℝ k (fun z : ℂ => (1+z*u)^((1/2:ℝ):ℂ)) (Complex.ofRealCLM 0) := by
    rw [map_zero]
    exact he.restrict_scalars ℝ
  exact hh.comp 0 (Complex.ofRealCLM.contDiff.contDiffAt)

lemma root_jet (u : ℂ) (k : ℕ) :
    iteratedDeriv k (root u) =ᶠ[𝓝 0]
      fun s => (falling k:ℂ) * u^k * ((1+(s:ℂ)*u) ^ (((1/2:ℝ):ℂ)-k)) := by
  induction k with
  | zero => filter_upwards with s; simp [root,falling]
  | succ k ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [ih.eventuallyEq_nhds,near_one u] with s he hs
    rw [he.deriv_eq]
    let c := ((1/2:ℝ):ℂ)-k
    have h : HasDerivAt (fun t : ℝ => 1+(t:ℂ)*u) u s := by
      simpa using (((hasDerivAt_id' s).ofReal_comp.mul_const u).const_add 1)
    have h' := ((Complex.hasStrictDerivAt_cpow_const (c:=c) hs).hasDerivAt.scomp s h).const_mul
      ((falling k:ℂ)*u^k)
    refine h'.deriv.trans ?_
    simp only [smul_eq_mul,c,falling,prod_range_succ,Complex.ofReal_mul,Complex.ofReal_sub,
      Complex.ofReal_natCast,Nat.cast_succ,pow_succ,sub_add_eq_sub_sub]
    ring

lemma root_zero (u : ℂ) (k : ℕ) :
    iteratedDeriv k (root u) 0 = (falling k:ℂ)*u^k := by
  simpa using (root_jet u k).self_of_nhds

lemma root_norm (u : ℂ) :
    (fun s : ℝ => (‖1+(s:ℂ)*u‖:ℂ)) =ᶠ[𝓝 0] root u * root (conj u) := by
  filter_upwards [near_one u] with s hs
  have hc : 1+(s:ℂ)*conj u = conj (1+(s:ℂ)*u) := by simp
  rw [Pi.mul_apply,root,root,hc,Complex.conj_cpow _ _ (Complex.slitPlane_arg_ne_pi hs),
    Complex.conj_ofReal,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.norm_cpow_real,
    ←Real.sqrt_eq_rpow,Real.sq_sqrt (norm_nonneg _)]

lemma iterated_complex {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    iteratedDeriv k (fun s => (f s : ℂ)) 0 = Complex.ofReal (iteratedDeriv k f 0) := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ',iteratedDeriv_succ']
    have hh : deriv (fun s => (f s : ℂ)) =ᶠ[𝓝 0] (fun s => Complex.ofReal (deriv f s)) := by
      filter_upwards [hf.eventually_analyticAt] with s hs
      exact hs.differentiableAt.hasDerivAt.ofReal_comp.deriv
    rw [hh.iteratedDeriv_eq,ih hf.deriv]

def side (u : ℂ) (s : ℝ) := ‖1+(s:ℂ)*u‖

lemma side_analytic (u : ℂ) : AnalyticAt ℝ (side u) 0 := by
  refine (ContDiffAt.norm ℝ (n:=ω) ?_ ?_).analyticAt
  · exact contDiffAt_const.add (Complex.ofRealCLM.contDiff.contDiffAt.mul contDiffAt_const)
  · simp

lemma side_deriv (u : ℂ) (n : ℕ) :
    Complex.ofReal (iteratedDeriv n (side u) 0) =
    ∑ j ∈ range (n+1), (n.choose j:ℂ)*((falling j:ℂ)*u^j)*
      ((falling (n-j):ℂ)*(conj u)^(n-j)) := by
  rw [←iterated_complex (side_analytic u),show (fun s => (side u s:ℂ)) =
      (fun s : ℝ => (‖1+(s:ℂ)*u‖:ℂ)) from rfl,(root_norm u).iteratedDeriv_eq,
    iteratedDeriv_mul (root_smooth u n) (root_smooth (conj u) n)]
  simp only [root_zero]

lemma falling_choose (n : ℕ) :
    falling n = n.factorial * Ring.choose (1/2:ℝ) n := by
  rw [← nsmul_eq_mul,← Ring.descPochhammer_eq_factorial_smul_choose]
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [falling,prod_range_succ,←falling,ih,descPochhammer_succ_right]
    simp [Polynomial.smeval_mul,Polynomial.smeval_natCast]

lemma falling_ne (n : ℕ) : falling n ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr fun j _ => ?_
  cases j with
  | zero => norm_num
  | succ j => push_cast; linarith [Nat.cast_nonneg (α:=ℝ) j]

end Polygon.Sharp.Perimeter
