import Polygon.OrbitSquareSineComplete

/-! Normalised Dirichlet sines on the unit square. Completeness is
applied first to the partial Fourier integrals and then to the slices. -/

noncomputable section
namespace Polygon.Square.Sine
open Real MeasureTheory Set Filter Topology
open scoped Polynomial

abbrev box := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def tensor (m n : ℕ) (z : ℝ × ℝ) := 2 * wave m z.1 * wave n z.2

theorem tensor_orthogonal {m n i j : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hi : 0 < i) (hj : 0 < j) :
    (∫ z in box, tensor m n z * tensor i j z) = if m=i ∧ n=j then 1 else 0 := by
  have he (z : ℝ × ℝ) : tensor m n z * tensor i j z =
      4*((wave m z.1 * wave i z.1) * (wave n z.2 * wave j z.2)) := by
    unfold tensor
    ring
  simp_rw [he]
  rw [integral_const_mul]
  change 4 * (∫ z in Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1,
    (wave m z.1 * wave i z.1) * (wave n z.2 * wave j z.2) ∂volume.prod volume) = _
  rw [setIntegral_prod_mul (fun x => wave m x * wave i x) (fun y => wave n y * wave j y),
    orthogonal_Icc hm hi, orthogonal_Icc hn hj]
  by_cases h : m = i <;> by_cases h' : n = j <;> norm_num [h, h']

private abbrev μ := volume.restrict (Icc (0:ℝ) 1)

private lemma tensor_ae {f : ℝ × ℝ → ℝ} (hf : Integrable f (μ.prod μ))
    (h : ∀ m n : ℕ, 0 < m → 0 < n → (∫ z, f z * tensor m n z ∂μ.prod μ) = 0) :
    f =ᵐ[μ.prod μ] 0 := by
  let G (n : ℕ) (x : ℝ) := ∫ y, f (x,y) * wave n y ∂μ
  have hi (n : ℕ) : Integrable (fun z => f z * wave n z.2) (μ.prod μ) :=
    hf.mul_bdd ((wave_cont n).comp continuous_snd).aestronglyMeasurable
      (Eventually.of_forall fun z => wave_bound n z.2)
  have hz (n : ℕ) (hn : 0 < n) : G n =ᵐ[μ] 0 := by
    refine complete_Icc (hi n).integral_prod_left fun m hm => ?_
    have hi' : Integrable (fun z => f z * wave n z.2 * wave m z.1) (μ.prod μ) :=
      (hi n).mul_bdd ((wave_cont m).comp continuous_fst).aestronglyMeasurable
        (Eventually.of_forall fun z => wave_bound m z.1)
    have he (z : ℝ × ℝ) : f z * tensor m n z = 2 * (f z * wave n z.2 * wave m z.1) := by
      unfold tensor
      ring
    have hh := h m n hm hn
    simp_rw [he] at hh
    rw [integral_const_mul, integral_prod _ hi'] at hh
    simp_rw [integral_mul_const] at hh
    exact (mul_eq_zero.mp hh).resolve_left two_ne_zero
  have hall : ∀ᵐ x ∂μ, ∀ n : ℕ, 0 < n → G n x = 0 := by
    apply ae_all_iff.mpr
    intro n
    by_cases hn : 0 < n
    · exact (hz n hn).mono fun _ he _ => he
    exact Eventually.of_forall fun _ h => (hn h).elim
  have hnorm : (∫ z, ‖f z‖ ∂μ.prod μ) = 0 := by
    rw [integral_prod _ hf.norm]
    apply integral_eq_zero_of_ae
    filter_upwards [hall, hf.prod_right_ae] with x hx hi
    have he : (fun y => f (x,y)) =ᵐ[μ] 0 := complete_Icc hi hx
    apply integral_eq_zero_of_ae
    filter_upwards [he] with y hy
    exact norm_eq_zero.mpr hy
  have hzero := (integral_eq_zero_iff_of_nonneg (fun _ => norm_nonneg _) hf.norm).mp hnorm
  exact hzero.mono fun _ hx => norm_eq_zero.mp hx

theorem tensor_complete {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f box)
    (h : ∀ m n : ℕ, 0 < m → 0 < n → (∫ z in box, f z * tensor m n z) = 0) :
    f =ᵐ[volume.restrict box] 0 := by
  have he : volume.restrict box = μ.prod μ :=
    (Measure.prod_restrict (μ := volume) (ν := volume) _ _).symm
  unfold IntegrableOn at hf
  rw [he] at hf ⊢
  exact tensor_ae hf fun m n hm hn => by rw [← he]; exact h m n hm hn

end Polygon.Square.Sine
