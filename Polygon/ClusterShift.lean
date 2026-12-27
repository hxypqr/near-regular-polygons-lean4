import Polygon.ClusterLinear

/-! # The limit of one complete spectral cluster

Only the sum of the normalized eigenvalue shifts is assumed to converge
inside each cluster. Individual shifts can redistribute across the
multiplicity space. Nonnegativity bounds each share by the sum.
-/

noncomputable section
namespace Polygon.Clusters
open Real Filter Finset
open scoped Topology

private lemma linearization {u v w T A : ℕ → ℝ} {c a : ℝ}
    (hu : Tendsto u atTop (𝓝 c)) (hv : Tendsto v atTop (𝓝 c))
    (hT : Tendsto T atTop (𝓝 a)) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ T i)
    (hA : ∀ i, u i*w i ≤ A i ∧ A i ≤ v i*w i) :
    Tendsto (fun i => A i - c*w i) atTop (𝓝 0) := by
  have he : Tendsto (fun i => (|u i-c|+|v i-c|)*T i) atTop (𝓝 0) := by
    simpa using (((hu.sub_const c).abs.add (hv.sub_const c).abs).mul hT)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) (fun i => ?_) he
  obtain ⟨hw₀,hw₁⟩ := hw i
  obtain ⟨ha,hb⟩ := hA i
  have h₁ : c-u i ≤ |u i-c|+|v i-c| := by
    linarith only [neg_le_abs (u i-c), abs_nonneg (v i-c)]
  have h₂ : v i-c ≤ |u i-c|+|v i-c| :=
    (le_abs_self _).trans (le_add_of_nonneg_left (abs_nonneg _))
  have hs : 0 ≤ |u i-c|+|v i-c| := by positivity
  simp only [Function.comp_apply]
  exact abs_le.mpr ⟨by linarith only [ha,mul_le_mul h₁ hw₁ hw₀ hs],
    by linarith only [hb,mul_le_mul h₂ hw₁ hw₀ hs]⟩

def cluster (x y : ℕ → ℝ) (B t : ℝ) (J : Finset ℕ) :=
  4*π*t*(∑ j ∈ J, (exp (-t*x j) - exp (-t*y j)))/B

variable {x y : ℕ → ℕ → ℝ} {B : ℕ → ℝ} {J : Finset ℕ} {a Λ t : ℝ}

/-- The heat limit follows from the sum of eigenvalue shifts on a
multiplicity block, without termwise convergence of the normalized shifts. -/
theorem cluster_limit (hB : ∀ i, 0 < B i) (hxy : ∀ i j, x i j ≤ y i j)
    (hx : ∀ j ∈ J, Tendsto (fun i => x i j) atTop (𝓝 Λ))
    (hy : ∀ j ∈ J, Tendsto (fun i => y i j) atTop (𝓝 Λ))
    (ha : Tendsto (fun i => (∑ j ∈ J, (y i j - x i j))/B i) atTop (𝓝 a))
    (t : ℝ) :
    Tendsto (fun i => cluster (x i) (y i) (B i) t J) atTop
      (𝓝 (4*π*t^2*exp (-t*Λ)*a)) := by
  let w := fun j i => (y i j - x i j)/B i
  let A := fun j i => (exp (-t*x i j) - exp (-t*y i j))/B i
  let c := t*exp (-t*Λ)
  have hs : Tendsto (fun i => ∑ j ∈ J, w j i) atTop (𝓝 a) := by
    simpa only [w,sum_div] using ha
  have hw (j i) : 0 ≤ w j i := div_nonneg (sub_nonneg.mpr (hxy i j)) (hB i).le
  have he {f : ℕ → ℝ} (h : Tendsto f atTop (𝓝 Λ)) :
      Tendsto (fun i => t*exp (-t*f i)) atTop (𝓝 c) :=
    (Real.continuous_exp.continuousAt.tendsto.comp (h.const_mul (-t))).const_mul t
  have herr (j : ℕ) (hj : j ∈ J) : Tendsto (fun i => A j i - c*w j i) atTop (𝓝 0) := by
    refine linearization (he (hy j hj)) (he (hx j hj)) hs
      (fun i => ⟨hw j i, single_le_sum (f := fun k => w k i) (fun k _ => hw k i) hj⟩) ?_
    intro i
    unfold A w
    rw [← mul_div_assoc,← mul_div_assoc]
    exact ⟨div_le_div_of_nonneg_right (exp_diff_lower ..) (hB i).le,
      div_le_div_of_nonneg_right (exp_diff_upper ..) (hB i).le⟩
  have hsum := (tendsto_finsetSum J herr).add (hs.const_mul c)
  simp only [sum_sub_distrib,← mul_sum,sub_add_cancel,sum_const_zero,zero_add] at hsum
  have h := hsum.const_mul (4*π*t)
  rw [show 4*π*t^2*exp (-t*Λ)*a = 4*π*t*(c*a) by unfold c;ring]
  simpa only [cluster,A,← sum_div,mul_div_assoc] using h

/-- The cut measure normalization b can be replaced by B if b/B tends
to β, giving exactly the coefficient in the normalized trace limit. -/
theorem cluster_limit_scaled {b : ℕ → ℝ} {β : ℝ}
    (hB : ∀ i, 0 < B i) (hb : ∀ i, 0 < b i)
    (hβ : Tendsto (fun i => b i/B i) atTop (𝓝 β))
    (hxy : ∀ i j, x i j ≤ y i j)
    (hx : ∀ j ∈ J, Tendsto (fun i => x i j) atTop (𝓝 Λ))
    (hy : ∀ j ∈ J, Tendsto (fun i => y i j) atTop (𝓝 Λ))
    (ha : Tendsto (fun i => (∑ j ∈ J, (y i j - x i j))/b i) atTop (𝓝 a))
    (t : ℝ) :
    Tendsto (fun i => cluster (x i) (y i) (B i) t J) atTop
      (𝓝 (4*π*β*t^2*exp (-t*Λ)*a)) := by
  have hs : Tendsto (fun i => (∑ j ∈ J, (y i j - x i j))/B i) atTop (𝓝 (β*a)) := by
    refine (hβ.mul ha).congr fun i => ?_
    rw [div_mul_div_comm,mul_comm (B i),mul_div_mul_left _ _ (hb i).ne']
  rw [show 4*π*β*t^2*exp (-t*Λ)*a = 4*π*t^2*exp (-t*Λ)*(β*a) by ring]
  exact cluster_limit hB hxy hx hy hs t

end Polygon.Clusters
