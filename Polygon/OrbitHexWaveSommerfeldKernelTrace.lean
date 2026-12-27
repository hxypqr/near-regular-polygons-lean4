import Polygon.OrbitHexWaveSommerfeldFiber

/-! A closed pair of kernels has an absolutely convergent operator trace
given by the spatial integral of its contracted diagonal. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter
open scoped InnerProductSpace ComplexConjugate

variable {k l : SpatialKernel} {A B : Operators Ambient} {ι : Type}

def fiberCoeff (hk : Controlled k) (hl : Controlled l) (v : Ambient) (y : Plane) : ℂ :=
  ⟪hl.mirror.column y,v⟫_ℂ * ⟪v,hk.column y⟫_ℂ

lemma fiberCoeff_eq (hk : Controlled k) (hl : Controlled l)
    (ha : Acts k A) (hb : Acts l B) (v : Ambient) :
    ⟪v,(A*B) v⟫_ℂ = ∫ y, fiberCoeff hk hl v y := by
  have hf := hk.fubini (f:=fun x => conj (v x)) (g:=⇑(B v))
    (continuous_star.measurable.comp (Lp.stronglyMeasurable v).measurable) (Lp.stronglyMeasurable _).measurable
    (Lp.memLp v).star (Lp.memLp _)
  rw [L2.inner_def]
  refine (integral_congr_ae ?_).trans (hf.trans (integral_congr_ae ?_))
  · filter_upwards [ha (B v)] with x hx
    change ⟪v x,A (B v) x⟫_ℂ = _
    simp [RCLike.inner_apply,hx,mul_comm]
  · filter_upwards [hb v] with y hy
    rw [fiberCoeff,hk.inner_column,hl.column_inner,hy,mul_comm]

lemma fiberCoeff_bound (hk : Controlled k) (hl : Controlled l) (v : Ambient) (y : Plane) :
    ‖fiberCoeff hk hl v y‖ ≤ ‖⟪v,hl.mirror.column y⟫_ℂ‖^2 + ‖⟪v,hk.column y⟫_ℂ‖^2 := by
  rw [fiberCoeff,norm_mul,norm_inner_symm]
  exact (show ∀ x y : ℝ, x*y ≤ x^2+y^2 from
    fun x y => by nlinarith [sq_nonneg (x-y)]) _ _

lemma fiberCoeff_control (hk : Controlled k) (hl : Controlled l)
    (b : HilbertBasis ι ℂ Ambient) :
    (∀ i, Integrable (fiberCoeff hk hl (b i))) ∧
    Summable (fun i => ∫ y, ‖fiberCoeff hk hl (b i) y‖) := by
  obtain ⟨F,hF,h₁⟩ := hl.mirror.column_bound
  obtain ⟨G,hG,h₂⟩ := hk.column_bound
  have hb (s : Finset ι) (y : Plane) :
      (∑ i ∈ s, ‖fiberCoeff hk hl (b i) y‖) ≤ (F + G) y := by
    refine (Finset.sum_le_sum (fun i _ => fiberCoeff_bound hk hl (b i) y)).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add ((b.orthonormal.sum_inner_products_le _).trans (h₁ y))
      ((b.orthonormal.sum_inner_products_le _).trans (h₂ y))
  have hi (i : ι) : Integrable (fiberCoeff hk hl (b i)) := by
    refine (hF.add hG).mono' ?_ (Eventually.of_forall (fun y => by simpa using hb {i} y))
    have hh : Measurable (fun y => ⟪hl.mirror.column y,b i⟫_ℂ) := by
      simp_rw [← inner_conj_symm _ (b i)]
      exact continuous_star.measurable.comp (hl.mirror.coeff_measurable _)
    exact (hh.mul (hk.coeff_measurable _)).aestronglyMeasurable
  refine ⟨hi,summable_of_sum_le (c:=∫ y, (F+G) y)
    (fun _ => integral_nonneg (fun _ => norm_nonneg _)) (fun s => ?_)⟩
  rw [← integral_finsetSum _ (fun i _ => (hi i).norm)]
  exact integral_mono (integrable_finsetSum _ (fun i _ => (hi i).norm)) (hF.add hG) (hb s)

theorem Controlled.swap (hk : Controlled k) (hl : Controlled l) :
    (∫ y, contract l k y y) = ∫ x, contract k l x x := by
  unfold contract
  rw [integral_integral_swap (f:=fun y x => l y x * k x y)]
  · simp_rw [mul_comm (l _ _) (k _ _)]
  obtain ⟨g,h,hg,hh,h₁⟩ := hk.2
  obtain ⟨p,q,hp,hq,h₂⟩ := hl.2
  refine ((hp.integrable_mul hh).mul_prod (hq.integrable_mul hg)).mono'
    (hl.1.mul (hk.1.comp measurable_swap)).aestronglyMeasurable ?_
  filter_upwards with z
  change ‖l z.1 z.2 * k z.2 z.1‖ ≤ p z.1 * h z.1 * (q z.2 * g z.2)
  rw [norm_mul,show p z.1 * h z.1 * (q z.2 * g z.2) =
    p z.1 * q z.2 * (g z.2 * h z.1) by ring]
  exact mul_le_mul (h₂ _ _) (h₁ _ _) (norm_nonneg _) ((norm_nonneg _).trans (h₂ _ _))

theorem Acts.trace (hk : Controlled k) (hl : Controlled l)
    (ha : Acts k A) (hb : Acts l B) (b : HilbertBasis ι ℂ Ambient) :
    HasSum (fun i => ⟪b i,(A*B) (b i)⟫_ℂ) (∫ x, contract k l x x) := by
  haveI : Countable ι := Controlled.countable b
  obtain ⟨hi,hs⟩ := fiberCoeff_control hk hl b
  simp_rw [fiberCoeff_eq hk hl ha hb]
  rw [← hk.swap hl]
  have he : (∫ y, ∑' i, fiberCoeff hk hl (b i) y) = ∫ y, contract l k y y := by
    apply integral_congr_ae
    filter_upwards with y
    exact (b.tsum_inner_mul_inner (hl.mirror.column y) (hk.column y)).trans (hk.contract_inner hl y)
  rw [← he]
  exact hasSum_integral_of_summable_integral_norm hi hs

end Polygon.Hexagon.Packet.Spectral.Window
