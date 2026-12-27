import Polygon.CornerRate

/-! Combine the real-axis erosion error and the Taylor interpolation estimate
at the normalization U = 4πt Θ used by the finite-spectrum argument. -/
noncomputable section
namespace Polygon.ShapeRate
open Filter Set Topology Real Wave MeasureTheory

theorem Arc.normalize {f : ℝ → ℝ → ℝ} {d : ℝ} (hf : Arc f d) :
    Arc (fun t s => 4*π*t*f t s) d := by
  have hmul {t x A : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) (h : ‖x‖ ≤ A) :
      ‖4*π*t*x‖ ≤ 4*π*A := by
    rw [norm_mul,Real.norm_of_nonneg (by have ht' := ht.1; positivity)]
    have hA := (norm_nonneg _).trans h
    exact mul_le_mul (mul_le_of_le_one_right (by positivity) ht.2.le) h (norm_nonneg _) (by positivity)
  constructor
  · obtain ⟨A,h⟩ := hf.error
    refine ⟨4*π*A,?_⟩
    filter_upwards [h,Ioo_mem_nhdsGT zero_lt_one] with t he ht
    intro s hs
    rw [mul_assoc (4*π) A]
    exact hmul ht (he s hs)
  · intro m
    obtain ⟨p,B,h⟩ := hf.derivatives m
    refine ⟨p,4*π*B,?_⟩
    filter_upwards [h,Ioo_mem_nhdsGT zero_lt_one] with t he ht
    refine ⟨he.1.const_smul (4*π*t),?_⟩
    intro s hs
    have hd : ContDiffWithinAt ℝ ((m+1:ℕ) : WithTop ℕ∞) (f t) (Icc 0 1) s := by
      simpa using he.1 s hs
    rw [iteratedDerivWithin_const_mul hs (uniqueDiffOn_Icc zero_lt_one) _ hd,mul_assoc (4*π) B]
    exact hmul ht (he.2 s hs)

def regularCoeff (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ContDiffWithinAt ℝ (k:ℕ) f (Icc 0 1) 0

lemma coeff_add {k : ℕ} {f g : ℝ → ℝ} (hf : regularCoeff k f) (hg : regularCoeff k g) :
    coeff (f+g) k = coeff f k + coeff g k := by
  rw [coeff,iteratedDerivWithin_add (left_mem_Icc.mpr zero_le_one) (uniqueDiffOn_Icc zero_lt_one)
    hf hg,add_div,coeff,coeff]

lemma coeff_scale {k : ℕ} {f : ℝ → ℝ} (hf : regularCoeff k f) (r : ℝ) :
    coeff (r • f) k = r * coeff f k := by
  rw [coeff,iteratedDerivWithin_const_smul (left_mem_Icc.mpr zero_le_one)
    (uniqueDiffOn_Icc zero_lt_one) r hf, smul_eq_mul, mul_div_assoc, coeff]

open CornerRate Erosion

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {P : ℝ → Body} {a C : ℝ}

lemma normalized_identity (M : Model L P a C) {t : ℝ} (ht : 0 < t) :
    (fun s => U (P s) t) = ((area ∘ P) + (-√π/2 * √t) • (perimeter ∘ P)) +
      ((4*π*t) • M.constant + (fun s => 4*π*t*M.residual t s)) := by
  funext s
  simp only [Pi.add_apply,Pi.smul_apply, smul_eq_mul, Function.comp_apply,
    U,Model.residual,sqrt_mul pi_pos.le]
  have hp : 0 < √π := by positivity
  have hs : 0 < √t := by positivity
  field_simp
  ring_nf
  simp only [Real.sq_sqrt pi_pos.le,Real.sq_sqrt ht.le]
  ring

/-- A single arc supplies a normalized coefficient and its three geometric
terms. All derivatives are taken on the same interval starting at zero. -/
theorem row (M : Model L P a C) (k : ℕ)
    (hA : regularCoeff k (area ∘ P)) (hP : regularCoeff k (perimeter ∘ P))
    (hC : regularCoeff k M.constant) {d : ℝ} (hf : Arc M.residual d) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      coeff (fun s => U (P s) t) k =
      coeff (area ∘ P) k + (-√π/2 * coeff (perimeter ∘ P) k)*√t +
      (4*π*coeff M.constant k)*t + coeff (fun s => 4*π*t*M.residual t s) k := by
  obtain ⟨_,_,h⟩ := hf.normalize.derivatives k
  filter_upwards [h,self_mem_nhdsWithin] with t he (ht : 0 < t)
  have hr : regularCoeff k (fun s => 4*π*t*M.residual t s) :=
    (he.1.of_le (by exact le_self_add)) 0 (left_mem_Icc.mpr zero_le_one)
  have h1 : regularCoeff k ((-√π/2 * √t) • (perimeter ∘ P)) :=
    ContDiffWithinAt.const_smul (-√π/2 * √t) hP
  have h2 : regularCoeff k ((4*π*t) • M.constant) := ContDiffWithinAt.const_smul (4*π*t) hC
  have h3 : regularCoeff k ((area ∘ P) + (-√π/2 * √t) • (perimeter ∘ P)) :=
    ContDiffWithinAt.add hA h1
  have h4 : regularCoeff k ((4*π*t) • M.constant + (fun s => 4*π*t*M.residual t s)) :=
    ContDiffWithinAt.add h2 hr
  rw [normalized_identity M ht,coeff_add h3 h4,coeff_add hA h1,coeff_add h2 hr,
    coeff_scale hP,coeff_scale hC]
  ring

/-- Sufficient arc data for an observed direction in the invariant slice.
The equality involves U itself. No estimate on any Taylor coefficient is
part of the realization hypothesis. -/
theorem from_models {m : ℕ} (Q : Fin m → ℝ → Body) (k : Fin m → ℕ)
    (w : Fin m → ℝ) (q : ℝ → ℝ) (M : ∀ i, Model L (Q i) a C)
    (ha : 0 < a) (hcut : (0.30:ℝ) < a^2) (hprob : DiskUpper L.μ L.path a)
    (hb : ∀ᵐ ω ∂L.μ, Bornology.IsBounded (L.path ω))
    (hs : ∀ i, regularCoeff (k i) (area ∘ Q i) ∧
      regularCoeff (k i) (perimeter ∘ Q i) ∧ regularCoeff (k i) (M i).constant)
    (hder : ∀ i, ∀ j : ℕ, ∃ (p : ℕ) (B : ℝ), ∀ᶠ t in 𝓝[>] (0:ℝ),
      ContDiffOn ℝ ((j:WithTop ℕ∞)+1) ((M i).residual t) (Icc 0 1) ∧
      ∀ s ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (j+1) ((M i).residual t) (Icc 0 1) s‖ ≤ B*(t⁻¹)^p)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), q t =
      ∑ i, w i * coeff (fun s => U (Q i s) t) (k i)) : Realization q := by
  obtain ⟨d,hd,hd'⟩ := exists_between hcut
  have hf (i) := (M i).arc ha hprob hb (by linarith : 0 < d) hd' (hder i)
  refine ⟨∑ i, w i * coeff (area ∘ Q i) (k i),
    ∑ i, w i * (-√π/2 * coeff (perimeter ∘ Q i) (k i)),
    ∑ i, w i * (4*π * coeff (M i).constant (k i)),d,m,w,k,
    fun i t s => 4*π*t*(M i).residual t s, hd,fun i => (hf i).normalize,?_⟩
  have hr := eventually_all.mpr (fun i =>
    row (M i) (k i) (hs i).1 (hs i).2.1 (hs i).2.2 (hf i))
  filter_upwards [he,hr] with t ht hr'
  rw [ht,Finset.sum_mul,Finset.sum_mul,← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [hr' i]
  ring

end Polygon.ShapeRate
