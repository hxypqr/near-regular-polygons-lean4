import Polygon.CutResponse
import Polygon.SpectralGrowth

/-! Normal limits of a diagonal kernel along a side. -/
noncomputable section
namespace Polygon.SideKernel
open Filter Topology Real Set Clusters

def flat (t r : ℝ) := (1 - exp (-(r^2/t))) / (4*π*t)
def scale (t r : ℝ) := 4*π*t^2/r^2

lemma flat_limit {t : ℝ} (ht : 0 < t) :
    Tendsto (fun r => scale t r * flat t r) (𝓝[>] (0:ℝ)) (𝓝 1) := by
  have hx : Tendsto (fun r : ℝ => r^2/t) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hd : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hd.pow 2).div_const t
    · filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      exact div_pos (sq_pos_of_pos hr) ht
  have hh : HasDerivAt (fun u : ℝ => 1 - exp (-u)) 1 0 := by
    simpa using (((hasDerivAt_id' (0:ℝ)).neg.exp).const_sub 1)
  refine (hh.tendsto_slope_zero_right.comp hx).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  simp only [Function.comp_apply,zero_add,neg_zero,exp_zero,sub_self,sub_zero,smul_eq_mul,scale,flat]
  field_simp

lemma flat_bound {t r : ℝ} (ht : 0 < t) :
    flat t r ≤ r^2/(4*π*t^2) := by
  have h := add_one_le_exp (-(r^2/t))
  have h' := (le_div_iff₀ ht).mp (show 1-exp (-(r^2/t)) ≤ r^2/t by linarith)
  unfold flat
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  convert mul_le_mul_of_nonneg_right h' (show 0 ≤ 4*π*t by positivity) using 1
  ring

variable {R : Body} {U : ℕ → ℝ → ℝ}

def HalfBound (R : Body) (U : ℕ → ℝ → ℝ) (r : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → Summable (fun j => exp (-t*eigen R j)*(U j r)^2) ∧
    ∑' j, exp (-t*eigen R j)*(U j r)^2 ≤ flat t r

lemma quotient {r : ℝ} (hr : 0 < r) (h : HalfBound R U r) (j : ℕ) :
    (U j r / r)^2 ≤ exp 1 / (4*π) * (1+eigen R j)^2 := by
  have hpos : 0 < eigen R j := lt_of_lt_of_le (first_positive R) (eigen_ordered R (Nat.zero_le j))
  obtain ⟨hs,hb⟩ := h (eigen R j)⁻¹ (by positivity)
  have hu := (hs.le_tsum j (fun _ _ => by positivity)).trans (hb.trans (flat_bound (by positivity)))
  rw [neg_mul,inv_mul_cancel₀ hpos.ne',exp_neg] at hu
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hpos.le (show eigen R j ≤ 1+eigen R j by linarith) 2)
    (show 0 ≤ exp 1 / (4*π) by positivity))
  field_simp at hu ⊢
  linarith

def diagonal (R : Body) (U : ℕ → ℝ → ℝ) (t r : ℝ) :=
  ∑' j, exp (-t*eigen R j)*(U j r)^2

lemma normal_limit {t q : ℝ} (ht : 0 < t) (g : ℕ → ℝ)
    (h : ∀ᶠ r in 𝓝[>] (0:ℝ), HalfBound R U r)
    (hu : ∀ j, Tendsto (fun r => (U j r / r)^2) (𝓝[>] (0:ℝ)) (𝓝 (q*(g j)^2))) :
    Tendsto (fun r => scale t r * diagonal R U t r)
      (𝓝[>] (0:ℝ)) (𝓝 (q * ∑' j, 4*π*t^2*exp (-t*eigen R j)*(g j)^2)) := by
  let f (r : ℝ) (j : ℕ) := 4*π*t^2*exp (-t*eigen R j)*(U j r/r)^2
  let C := 4*π*t^2*(exp 1 / (4*π))
  have ht' := heat_summable R (half_pos ht)
  have hb := ht'.mul_left (C*((2:ℕ).factorial:ℝ)/(t/2)^2*exp (t/2))
  have ha (j) : Tendsto (fun r => f r j) (𝓝[>] (0:ℝ))
      (𝓝 (q*(4*π*t^2*exp (-t*eigen R j)*(g j)^2))) := by
    convert (hu j).const_mul (4*π*t^2*exp (-t*eigen R j)) using 2
    ring
  have hd : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ j, ‖f r j‖ ≤
      C*((2:ℕ).factorial:ℝ)/(t/2)^2*exp (t/2)*exp (-(t/2)*eigen R j) := by
    filter_upwards [h,self_mem_nhdsWithin] with r hr (hp : 0 < r) j
    unfold f
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left (quotient hp hr j) (by positivity)) ?_
    convert mul_le_mul_of_nonneg_left (heat_poly ht (eigen_nonneg R j) 2)
      (show 0 ≤ C by unfold C; positivity) using 1 <;> unfold C <;> ring
  have hl := tendsto_tsum_of_dominated_convergence (f := f) hb ha hd
  rw [tsum_mul_left] at hl
  refine hl.congr (fun r => ?_)
  rw [diagonal,← tsum_mul_left]
  apply tsum_congr
  intro j
  unfold f scale
  rw [div_pow]
  ring

end Polygon.SideKernel
