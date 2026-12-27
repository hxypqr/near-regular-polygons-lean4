import Polygon.OrbitTransferPull

/-! Applying a scalar Taylor expansion to the finite marked spectrum. -/
noncomputable section
namespace Polygon
namespace Transfer
open Wave Real Filter Topology Finset Module Asymptotics
open scoped ContDiff

def coeff (φ : ℝ → ℝ) (e : ℝ) (j : ℕ) : ℝ := iteratedDeriv j φ e / j.factorial

lemma taylor {φ : ℝ → ℝ} {e : ℝ} {n : ℕ} (hφ : ContDiffAt ℝ (n:ℕ) φ e) :
    (fun y => φ y - ∑ j ∈ range (n+1), coeff φ e j * (y-e)^j) =o[𝓝 e]
      fun y => (y-e)^n := by
  obtain ⟨s,hs,hf⟩ := hφ.contDiffOn le_rfl (by simp)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hs
  have he : e ∈ Metric.ball e r := Metric.mem_ball_self hr
  have h := taylor_isLittleO (convex_ball e r) he (hf.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hr)] at h
  refine h.congr' (Eventually.of_forall fun y => ?_) EventuallyEq.rfl
  simp only [taylor_within_apply]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [coeff,iteratedDerivWithin_of_isOpen Metric.isOpen_ball he,smul_eq_mul]
  ring

lemma evaluate {φ u : ℝ → ℝ} {e : ℝ} {n : ℕ} (hφ : ContDiffAt ℝ (n:ℕ) φ e)
    (hu : (fun t => u t - e) =O[𝓝[>] 0] fun t => t) :
    extract n (φ ∘ u) =
      ∑ j ∈ range (n+1), coeff φ e j * extract n (fun t => (u t-e)^j) := by
  have h₀ : Tendsto u (𝓝[>] 0) (𝓝 e) := by
    simpa using (hu.trans_tendsto (show Tendsto (fun t : ℝ => t)
      (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds)).add_const e
  have h := ((taylor hφ).comp_tendsto h₀).trans_isBigO (hu.pow n)
  let p := ∑ j ∈ range (n+1), coeff φ e j • (fun t => (u t-e)^j)
  have he : extract n (φ ∘ u) = extract n p := by
    apply extract_eq
    simpa only [Function.comp_def,p,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h
  rw [he]
  simp only [p,map_sum,map_smul,smul_eq_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℕ}

lemma along {F : E → ℝ} (hF : ContDiffAt ℝ (n:ℕ) F 0) (x : E) :
    jet n F x = extract n (F ∘ line x) := by
  have hu : (fun t : ℝ => t - 0) =O[𝓝[>] 0] fun t => t := by
    simpa using isBigO_refl (fun t : ℝ => t) (𝓝[>] 0)
  have h := evaluate (u := id) (smooth_line hF x) hu
  rw [Function.comp_id] at h
  rw [jet,Finset.sum_apply,h]
  apply sum_congr rfl
  intro j hj
  have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
  have h' := hF.of_le (show (j:WithTop ℕ∞) ≤ n by exact_mod_cast hj')
  simp only [id_eq,sub_zero,extract_pow hj',mul_one]
  rw [← coeff_line h' x,Wave.coeff,coeff,iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc zero_lt_one) (smooth_line h' x) (Set.left_mem_Icc.mpr zero_le_one)]

end Transfer
end Polygon
