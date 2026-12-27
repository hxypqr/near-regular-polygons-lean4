import Polygon.OrbitSquareMatrixJet

/-! Peano expansions at the double eigenvalue. These results use only
the specified Taylor limits and so do not require fourth derivatives. -/
noncomputable section
namespace Polygon.Square.MatrixSplit
open Filter Topology Set
open scoped ContDiff
open Wave

variable {f g Q r s : ℝ → ℝ} {B : ℝ → Mat} {u v b c : ℝ}

/-- f(t) = u t + o(t) at zero. -/
def Linear (f : ℝ → ℝ) (u : ℝ) :=
  Tendsto (fun t => f t / t) (𝓝[≠] 0) (𝓝 u)

/-- f(t) = u t + b t² + o(t²) at zero. -/
def Quadratic (f : ℝ → ℝ) (u b : ℝ) :=
  Tendsto (fun t => (f t - u*t) / t^2) (𝓝[≠] 0) (𝓝 b)

lemma Quadratic.linear (hf : Quadratic f u b) : Linear f u := by
  have ht : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  unfold Quadratic at hf
  have hh := (ht.mul hf).const_add u
  rw [zero_mul, add_zero] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  field_simp
  ring

lemma Quadratic.of_contDiffAt (hf : ContDiffAt ℝ 2 f 0) (hz : f 0 = 0) :
    Quadratic f (coeff f 1) (coeff f 2) := by
  obtain ⟨U,hU,hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhds_iff.mp hU
  have h₀ := Metric.mem_ball_self (x := (0 : ℝ)) hε
  have hT := Real.taylor_tendsto (n := 2) (convex_ball (0:ℝ) ε) h₀ (hfU.mono hsub)
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds (0:ℝ) hε)] at hT
  have hE (x : ℝ) : taylorWithinEval f 2 (Metric.ball 0 ε) 0 x =
      coeff f 1 * x + coeff f 2 * x^2 := by
    have hh (k : ℕ) : iteratedDerivWithin k f (Metric.ball 0 ε) 0 = iteratedDeriv k f 0 :=
      iteratedDerivWithin_of_isOpen Metric.isOpen_ball h₀
    rw [taylor_within_apply, coeff_eq (hf.of_le (by norm_num) : ContDiffAt ℝ (1:ℕ) f 0),
      coeff_eq (k:=2) hf]
    norm_num [Finset.sum_range_succ, hh, Nat.factorial, hz]
    ring
  have hlim := (hT.mono_left (show (𝓝[≠] (0:ℝ)) ≤ 𝓝 (0:ℝ) from nhdsWithin_le_nhds)).add_const
    (coeff f 2)
  rw [zero_add] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [hE,sub_zero]
  field_simp
  ring

theorem second_limit (he : Q =ᶠ[𝓝 0] f*f + g*g)
    (hf : Linear f u) (hg : Linear g v) :
    Tendsto (fun t => Q t/t^2) (𝓝[≠] 0) (𝓝 (u^2+v^2)) := by
  unfold Linear at hf hg
  apply ((hf.pow 2).add (hg.pow 2)).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [ht, Pi.add_apply, Pi.mul_apply, div_pow]
  ring

theorem third_limit (he : Q =ᶠ[𝓝 0] f*f + g*g)
    (hf : Quadratic f u b) (hg : Quadratic g v c) :
    Tendsto (fun t => (Q t - (u^2+v^2)*t^2)/t^3) (𝓝[≠] 0) (𝓝 (2*(u*b+v*c))) := by
  have h₁ := hf.linear
  have h₂ := hg.linear
  unfold Linear at h₁ h₂
  unfold Quadratic at hf hg
  have hlim := ((h₁.add_const u).mul hf).add ((h₂.add_const v).mul hg)
  rw [show (u+u)*b+(v+v)*c = 2*(u*b+v*c) by ring] at hlim
  apply hlim.congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t he (ht : t ≠ 0)
  simp only [he, Pi.add_apply, Pi.mul_apply]
  field_simp
  ring

theorem fourth_limit (he : Q =ᶠ[𝓝 0] f*f + g*g)
    (hf : Quadratic f 0 b) (hg : Quadratic g 0 c) :
    Tendsto (fun t => Q t/t^4) (𝓝[≠] 0) (𝓝 (b^2+c^2)) := by
  unfold Quadratic at hf hg
  apply ((hf.pow 2).add (hg.pow 2)).congr'
  filter_upwards [he.filter_mono nhdsWithin_le_nhds] with t ht
  simp only [ht, Pi.add_apply, Pi.mul_apply, zero_mul, sub_zero, div_pow]
  ring

theorem Family.expansions (he : Family B r s 0) (hc : r 0 = s 0)
    (hd : ∀ i j, ContDiffAt ℝ 2 (fun t => B t i j) 0) :
    Quadratic (h ∘ B) (coeff (h ∘ B) 1) (coeff (h ∘ B) 2) ∧
    Quadratic (a ∘ B) (coeff (a ∘ B) 1) (coeff (a ∘ B) 2) := by
  have ⟨h₀,g₀⟩ := he.collision hc
  exact ⟨Quadratic.of_contDiffAt (((hd 0 0).sub (hd 1 1)).div_const _) h₀,
    Quadratic.of_contDiffAt (hd 0 1) g₀⟩

theorem Family.fourth_limit (he : Family B r s 0) (hc : r 0 = s 0)
    (hd : ∀ i j, ContDiffAt ℝ 2 (fun t => B t i j) 0)
    (hh : coeff (h ∘ B) 1 = 0) (ha : coeff (a ∘ B) 1 = 0) :
    Tendsto (fun t => discriminant r s t / t^4) (𝓝[≠] 0)
      (𝓝 (coeff (h ∘ B) 2 ^ 2 + coeff (a ∘ B) 2 ^ 2)) := by
  have hx := he.expansions hc hd
  rw [hh,ha] at hx
  exact MatrixSplit.fourth_limit he.formula hx.1 hx.2

end Polygon.Square.MatrixSplit
