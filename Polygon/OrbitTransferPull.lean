import Polygon.OrbitTransferFinite

/-! A linear extension of evaluation on Taylor polynomials along a line.
It is applied to individual powers of eigenvalue differences, which need
not themselves be differentiable. Only sums of smooth spectral tests
are required to have Taylor expansions. -/
noncomputable section
namespace Polygon
namespace Transfer
open Wave Real Filter Topology Finset Module Asymptotics
open scoped ContDiff

private def null : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | Tendsto f (𝓝[>] 0) (𝓝 0)}
  add_mem' := fun {f g} hf hg => by
    change Tendsto (fun x => f x + g x) (𝓝[>] 0) (𝓝 0)
    simpa only [zero_add] using Tendsto.add
      (show Tendsto f (𝓝[>] 0) (𝓝 0) from hf)
      (show Tendsto g (𝓝[>] 0) (𝓝 0) from hg)
  smul_mem' := fun c f hf => by
    change Tendsto (fun x => c * f x) (𝓝[>] 0) (𝓝 0)
    simpa only [mul_zero] using (show Tendsto f (𝓝[>] 0) (𝓝 0) from hf).const_mul c
  zero_mem' := tendsto_const_nhds

private theorem extendsLimit : ∃ L : Dual ℝ (ℝ → ℝ),
    ∀ f c, Tendsto f (𝓝[>] 0) (𝓝 c) → L f = c := by
  have hh : (fun _ : ℝ => (1:ℝ)) ∉ null := by
    intro h
    exact zero_ne_one (tendsto_nhds_unique (show Tendsto (fun _ : ℝ => (1:ℝ))
      (𝓝[>] 0) (𝓝 0) from h) tendsto_const_nhds)
  obtain ⟨L,hL,hk⟩ := Submodule.exists_le_ker_of_notMem hh
  refine ⟨(L (fun _ => 1))⁻¹ • L,fun f c hf => ?_⟩
  have h : f - c • (fun _ : ℝ => (1:ℝ)) ∈ null := by
    change Tendsto (fun x => f x - c * 1) (𝓝[>] 0) (𝓝 0)
    simpa only [sub_self,mul_one] using hf.sub_const c
  have he := LinearMap.mem_ker.mp (hk h)
  rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at he
  rw [LinearMap.smul_apply,smul_eq_mul,he,mul_comm c,inv_mul_cancel_left₀ hL]

private def lim := extendsLimit.choose

private lemma lim_eq {f : ℝ → ℝ} {c : ℝ} (h : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    lim f = c := extendsLimit.choose_spec f c h

private def shift : Module.End ℝ (ℝ → ℝ) where
  toFun f := fun t => (f t - lim f) / t
  map_add' f g := by funext t; simp only [Pi.add_apply,map_add]; ring
  map_smul' c f := by
    funext t
    simp only [Pi.smul_apply,map_smul,smul_eq_mul,RingHom.id_apply]
    ring

private def pull : ℕ → Dual ℝ (ℝ → ℝ)
  | 0 => lim
  | j+1 => (pull j).comp shift

private lemma pull_zero {n j : ℕ} (hj : j ≤ n) {f : ℝ → ℝ}
    (hf : Tendsto (fun t => f t / t^n) (𝓝[>] 0) (𝓝 0)) : pull j f = 0 := by
  have aux : ∀ {f : ℝ → ℝ} {n : ℕ}, Tendsto (fun t => f t / t^n) (𝓝[>] 0) (𝓝 0) → lim f = 0 := by
    intro f n hf
    apply lim_eq
    have h₀ := hf.mul ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow n)
    rw [zero_mul] at h₀
    apply h₀.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact div_mul_cancel₀ _ (pow_ne_zero n (ne_of_gt (show 0 < t from ht)))
  induction j generalizing n f with
  | zero => exact aux hf
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      change pull j (shift f) = 0
      have he : Tendsto (fun t => shift f t / t^n) (𝓝[>] 0) (𝓝 0) := by
        apply hf.congr'
        filter_upwards with t
        change f t / t^(n+1) = ((f t - lim f)/t)/t^n
        rw [aux hf, sub_zero,div_div,pow_succ']
      exact ih (Nat.le_of_succ_le_succ hj) he

private lemma pull_congr {f g : ℝ → ℝ} (h : f =ᶠ[𝓝[>] 0] g) (j : ℕ) :
    pull j f = pull j g := by
  rw [← sub_eq_zero,← map_sub]
  apply pull_zero (n := j) le_rfl
  apply tendsto_const_nhds.congr'
  filter_upwards [h] with t ht
  simp only [Pi.sub_apply,ht,sub_self,zero_div]

private lemma pull_pow (j n : ℕ) : pull j (fun t => t^n) = if n = j then 1 else 0 := by
  have h : lim (fun t => t^n) = (0:ℝ)^n := lim_eq
    ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow n)
  induction j generalizing n with
  | zero =>
    rw [pull,h]
    cases n <;> simp
  | succ j ih =>
    rw [pull,LinearMap.comp_apply]
    cases n with
    | zero =>
      have he : shift (fun t => t^0) = 0 := by
        funext t
        change (t^0 - lim (fun t => t^0))/t = 0
        rw [h,pow_zero,pow_zero,sub_self,zero_div]
      rw [he,map_zero,if_neg (Nat.succ_ne_zero _).symm]
    | succ n =>
      have he : shift (fun t => t^(n+1)) =ᶠ[𝓝[>] 0] fun t => t^n := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        change (t^(n+1) - lim (fun t => t^(n+1)))/t = _
        rw [h,zero_pow (by omega),sub_zero,pow_succ,mul_div_cancel_right₀ _
          (ne_of_gt (show 0 < t from ht))]
      rw [pull_congr he,ih]
      · simp
      · exact lim_eq ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).pow n)

def extract (n : ℕ) : Dual ℝ (ℝ → ℝ) := ∑ j ∈ range (n+1), pull j

lemma extract_pow {n j : ℕ} (hj : j ≤ n) :
    extract n (fun t => t^j) = 1 := by
  simp [extract,LinearMap.sum_apply,pull_pow,mem_range,Nat.lt_succ_of_le hj]

lemma extract_eq {f g : ℝ → ℝ} {n : ℕ}
    (h : (fun t => f t - g t) =o[𝓝[>] 0] fun t => t^n) : extract n f = extract n g := by
  rw [← sub_eq_zero,← map_sub,extract,LinearMap.sum_apply]
  apply sum_eq_zero
  intro j hj
  exact pull_zero (Nat.le_of_lt_succ (mem_range.mp hj)) h.tendsto_div_nhds_zero

end Transfer
end Polygon
