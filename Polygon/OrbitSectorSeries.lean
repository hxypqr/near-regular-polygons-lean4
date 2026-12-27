import Polygon.OrbitSectorEven

/-! # Matching the Poisson integral with the power series used in the wedge -/

noncomputable section
namespace Polygon
namespace CornerRate.Sector
open Real MeasureTheory Filter Topology Set Angle

variable {ν u : ℝ}

private lemma symmetrize (hν : 1 ≤ ν) (u : ℝ) :
    (∫ s in (-1:ℝ)..1, psi ν s * cosh (s*u)) =
      ∫ s in (-1:ℝ)..1, psi ν s * exp (s*u) := by
  let f := fun s => psi ν s * exp (s*u)
  have hc : Continuous f := (psi_cont hν).mul (by fun_prop)
  have he : (fun s => psi ν s * cosh (s*u)) = fun s => (f s + f (-s))/2 := by
    funext s
    simp only [f,psi,cosh_eq,neg_sq,neg_mul]
    ring
  rw [he,intervalIntegral.integral_div,intervalIntegral.integral_add (hc.intervalIntegrable _ _)
    ((show Continuous (fun s => f (-s)) from hc.comp continuous_neg).intervalIntegrable _ _),intervalIntegral.integral_comp_neg f,neg_neg]
  change ((∫ x in (-1:ℝ)..1, f x)+(∫ x in (-1:ℝ)..1, f x))/2 = _
  exact add_self_div_two _

private lemma integral_series (hν : 1 ≤ ν) (hu : 0 < u) :
    HasSum (fun k : ℕ => (u^(2*k) / (Nat.factorial (2*k):ℝ)) * evenMoment ν k)
      (∫ s in (-1:ℝ)..1, psi ν s * exp (s*u)) := by
  let F := fun (k : ℕ) s => psi ν s * ((s*u)^(2*k) / (Nat.factorial (2*k):ℝ))
  let H := fun (k : ℕ) s => ‖psi ν s‖ * (u^(2*k) / (Nat.factorial (2*k):ℝ))
  have hc (k) : Continuous (F k) := (psi_cont hν).mul (by fun_prop)
  have he : HasSum (fun k => ∫ s in (-1:ℝ)..1, F k s)
      (∫ s in (-1:ℝ)..1, psi ν s * cosh (s*u)) := by
    apply intervalIntegral.hasSum_integral_of_dominated_convergence H
      (fun k => (hc k).aestronglyMeasurable)
    · intro k
      filter_upwards with s hs
      rw [uIoc_of_le (by norm_num : (-1:ℝ) ≤ 1)] at hs
      have hm : ‖s‖ ≤ 1 := by rw [Real.norm_eq_abs,abs_le]; exact ⟨hs.1.le,hs.2⟩
      unfold F H
      rw [norm_mul,norm_div,norm_pow,norm_mul,Real.norm_of_nonneg hu.le,
        Real.norm_of_nonneg (Nat.cast_nonneg _)]
      gcongr
      exact mul_le_of_le_one_left hu.le hm
    · filter_upwards with s _
      exact (hasSum_cosh u).summable.mul_left _
    · simp only [H,tsum_mul_left,(hasSum_cosh u).tsum_eq]
      exact ((psi_cont hν).norm.mul continuous_const).intervalIntegrable _ _
    filter_upwards with s _
    exact (hasSum_cosh (s*u)).mul_left _
  rw [symmetrize hν] at he
  apply he.congr_fun
  intro k
  rw [evenMoment,← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro s _
  unfold F
  rw [mul_pow]
  ring

theorem bessel_series (hν : 1 ≤ ν) (hu : 0 < u) :
    HasSum (fun k : ℕ => (u/2)^ν * ((u/2)^2)^k /
      ((k.factorial:ℝ)*Gamma (ν+k+1))) (Angle.bessel ν u) := by
  have h := ((integral_series hν hu).mul_left (u^ν)).div_const
    (2^ν * Gamma (ν+1) * beta ν)
  have he : u^ν * (∫ s in (-1:ℝ)..1, psi ν s * exp (s*u)) =
      ∫ s in Ioc (-1:ℝ) 1, psi ν s * (u^ν * exp (s*u)) := by
    rw [intervalIntegral.integral_of_le (by norm_num),← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with s
    ring
  rw [he] at h
  apply h.congr_fun
  intro k
  have hb := beta_pos hν
  have hg := Gamma_pos_of_pos (by linarith : 0 < ν+1)
  have hg' := Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α:=ℝ) k] : 0 < ν+k+1)
  rw [even_formula hν,div_rpow hu.le (by norm_num : (0:ℝ) ≤ 2),pow_mul,
    div_pow,div_pow,show (2:ℝ)^2 = 4 by norm_num]
  field_simp

end CornerRate.Sector
end Polygon
