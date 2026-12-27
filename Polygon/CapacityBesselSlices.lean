import Polygon.CapacityBesselTrace
import Polygon.CapacityBesselRadial
import Polygon.CapacityBesselReconstruct
import Polygon.CapacitySeries

/-! Reconstruction of a normalized sector solution from the radial
equations of its angular moments. No expansion or Fourier convergence
is assumed on any arc. -/

noncomputable section
namespace Polygon.Capacity.BesselTrace
open Real Set

/-- Radius x runs from zero to one, angle t from zero to π. The
solution is divided by the common scaling factor R^ν. -/
structure Slices (T : BesselTrace) (u : ℝ → ℝ → ℝ) : Prop where
  continuous : ∀ x ∈ Ioo (0:ℝ) 1, Continuous (u x)
  outer : u 1 = T.trace
  radial : ∀ n : ℕ, Bessel.Radial (((n:ℝ)+1)*T.ν) T.τ (fun x => Arc.coeff (u x) n)

variable {T : BesselTrace} {u : ℝ → ℝ → ℝ} {x R r θ : ℝ}

lemma order_bound (T : BesselTrace) (n : ℕ) : 1 ≤ ((n:ℝ)+1)*T.ν := by
  nlinarith [T.low,Nat.cast_nonneg (α:=ℝ) n]

lemma Slices.mode (h : T.Slices u) (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    Arc.coeff (u x) n = T.expansion.coeff (n+1) * x^(((n:ℝ)+1)*T.ν) *
      Bessel.F (((n:ℝ)+1)*T.ν) (T.τ*x^2) := by
  have he := Bessel.radial_formula (T.order_bound n) T.nonneg T.small (h.radial n) hx
  rw [h.outer, Bessel.profile, ← mul_assoc] at he
  exact he

lemma uniform_bound (T : BesselTrace) : ∃ M : ℝ, ∀ j, |T.expansion.coeff j| ≤ M := by
  obtain ⟨K,hK⟩ := (isCompact_Icc (a := (0:ℝ)) (b := π)).exists_bound_of_continuousOn
    T.continuous.continuousOn
  exact ⟨3*K, T.coefficient_bound (fun t ht => hK t ht)⟩

lemma Slices.summable (h : T.Slices u) (hx : x ∈ Ioo (0:ℝ) 1) :
    Summable (Arc.coeff (u x)) := by
  obtain ⟨M,hM⟩ := T.uniform_bound
  have hp := (abs_nonneg _).trans (hM 0)
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one hx.1.le hx.2).mul_left (M*(4/3))) ?_
  intro n
  have hx' : x^(((n:ℝ)+1)*T.ν) ≤ x^n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le
      (by nlinarith [T.low,Nat.cast_nonneg (α:=ℝ) n])
  have hz : T.τ*x^2 ≤ 1 :=
    mul_le_one₀ T.small (sq_nonneg _) (pow_le_one₀ hx.1.le hx.2.le)
  have hf := (Bessel.range_bound (T.order_bound n)
    (mul_nonneg T.nonneg (sq_nonneg _)) hz).2
  rw [Real.norm_eq_abs,h.mode (Ioo_subset_Icc_self hx), abs_mul, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg hx.1.le _), mul_right_comm M]
  exact mul_le_mul (mul_le_mul (hM _) hx' (Real.rpow_nonneg hx.1.le _) hp)
    hf (abs_nonneg _) (mul_nonneg hp (pow_nonneg hx.1.le _))

theorem Slices.wave (h : T.Slices u) (hR : 0 < R) (hr : 0 < r) (hs : r < R/2)
    (hθ : T.ν*θ ∈ Icc 0 π) :
    R^T.ν * u (r/R) (T.ν*θ) = T.expansion.wave R r θ := by
  obtain ⟨M,hM⟩ := T.uniform_bound
  have hx : r/R ∈ Ioo (0:ℝ) 1 := ⟨div_pos hr hR, (div_lt_one hR).mpr (by linarith)⟩
  have hh := (Arc.reconstruct (h.continuous _ hx) (h.summable hx) hθ).mul_left (R^T.ν)
  apply hh.unique
  apply (T.expansion.series hM hR hr hs θ).congr_fun
  intro n
  have hp : (r/R)^(((n:ℝ)+1)*T.ν) = (r/R)^((n:ℝ)*T.ν) * (r^T.ν / R^T.ν) := by
    rw [add_mul,one_mul,Real.rpow_add hx.1, ← Real.div_rpow hr.le hR.le]
  rw [h.mode (Ioo_subset_Icc_self hx), hp]
  simp only [Expansion.fourierTerm, Expansion.z, expansion,Arc.basis]
  have hRν : 0 < R^T.ν := Real.rpow_pos_of_pos hR _
  field_simp

end Polygon.Capacity.BesselTrace
