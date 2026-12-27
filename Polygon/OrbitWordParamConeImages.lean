import Polygon.OrbitWordParamConeGeometricSeries

/-! # Abel synthesis of geometrical and diffracted angular contributions -/

noncomputable section
namespace Polygon.CornerRate.Angle.Geometric
open Real MeasureTheory Set Filter Topology Sommerfeld
variable {d k a : ℝ}

def term (k u B : ℝ) (n : ℕ) :=
  cos ((n+1:ℝ)*B) * (π * bessel ((n+1:ℝ)*k) u)

def sheet (k u B : ℝ) :=
  π/(2*k) * images k u B - diffraction k u (k*π) B 0

def regular (k B : ℝ) : Prop := ∀ j : ℤ, |(B+j*(2*π))/k| ≠ π

lemma abel {f : ℕ → ℝ} {v : ℝ} (h : HasSum f v) :
    Tendsto (fun d : ℝ => ∑' n : ℕ, exp (-((n+1:ℝ)*d)) * f n)
      (𝓝[>] 0) (𝓝 v) := by
  rw [← h.tsum_eq]
  apply tendsto_tsum_of_dominated_convergence h.summable.norm
  · intro n
    have hc : Continuous (fun d : ℝ => exp (-((n+1:ℝ)*d)) * f n) := by fun_prop
    simpa only [mul_zero,neg_zero,exp_zero,one_mul] using
      (hc.continuousWithinAt (x:=0) (s:=Ioi 0)).tendsto
  · filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d) n
    rw [norm_mul,Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _) (exp_le_one_iff.mpr (by
      exact neg_nonpos.mpr (by positivity)))

lemma damped_sum {u : ℝ} (hk : 1 ≤ k) (hu : 0 < u) (hd : 0 < d) (B : ℝ) :
    HasSum (fun n : ℕ => exp (-((n+1:ℝ)*d)) * term k u B n)
      (geometric k u B d - (∫ x in Ioc (0:ℝ) π, exp (u*cos x)) * (1/2) -
        diffraction k u (k*π) B d) := by
  have hp : 0 < k := by linarith
  refine ((geometric_sum hd k u B).sub (diffraction_sum hp hu hd (k*π) B)).congr_fun ?_
  intro n
  have hν : 1 ≤ ((n:ℝ)+1)*k := one_le_mul_of_one_le_of_one_le (by simp) hk
  rw [term,← sub_eq_zero.mp (Sommerfeld.error_zero hν hu),← mul_assoc (n+1:ℝ) k π]
  ring

theorem synthesis {u B C D v : ℝ} (hk : 1 ≤ k) (hu : 0 < u)
    (hB : regular k B) (hC : regular k C)
    (h : HasSum (fun n => D * (term k u B n - term k u C n)) v) :
    v = D * (sheet k u B - sheet k u C) := by
  have hp : 0 < k := by linarith
  have hs (A : ℝ) (hA : regular k A) :=
    (geometric_limit hp u hA).sub (diffraction_limit hp hu (k*π) A)
  refine tendsto_nhds_unique (abel h) ?_
  refine (((hs B hB).sub (hs C hC)).const_mul D).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with d (hd : 0 < d)
  have ht := ((damped_sum hk hu hd B).sub (damped_sum hk hu hd C)).mul_left D
  symm
  refine Eq.trans ?_ (ht.tsum_eq.trans ?_)
  · apply tsum_congr
    intro n
    ring
  · ring

end Polygon.CornerRate.Angle.Geometric
