import Polygon.CornerRateArea

/-! Approximation from above of a possibly degenerate normal fan by
adding a positive constant to its support numbers. -/

noncomputable section
namespace Polygon.CornerRate
open Real MeasureTheory Set Tangential Topology Filter
open scoped Pointwise

variable {n : ℕ} {h : ℝ → ℝ}

def enlarge (n : ℕ) (h : ℝ → ℝ) (k : ℕ) := fun θ => h θ + step k * apothem n

lemma enlarge_width (hn : 3 ≤ n) (h : ℝ → ℝ) (k : ℕ) (i : Fin n) :
    width (enlarge n h k) i = width h i + step k := by
  have he : width (enlarge n h k) i = width h i + step k * width (base n) i := by
    unfold width enlarge base edgeWidth edgeOffset
    ring
  rw [he,width_base hn,mul_one]

lemma enlarge_periodic (hh : Function.Periodic h (2*π)) (n k : ℕ) :
    Function.Periodic (enlarge n h k) (2*π) := by
  intro θ
  rw [enlarge,enlarge,hh]

lemma areaForm_limit (hn : 3 ≤ n) (h : ℝ → ℝ) :
    Tendsto (fun k => areaForm n (enlarge n h k)) atTop (𝓝 (areaForm n h)) := by
  unfold areaForm
  apply Tendsto.div_const
  apply tendsto_finsetSum
  intro i _
  simp_rw [enlarge_width hn]
  have h₁ := (step_lim.mul_const (apothem n)).const_add (h (normal i))
  have h₂ := step_lim.const_add (width h i)
  rw [zero_mul,add_zero] at h₁
  rw [add_zero] at h₂
  exact h₁.mul h₂

lemma shape_closed (n : ℕ) (h : ℝ → ℝ) : IsClosed (shape n h) := by
  rw [shape,setOf_forall]
  apply isClosed_iInter
  intro i
  exact isClosed_le (face (normal i)).continuous_of_finiteDimensional continuous_const

lemma shape_finite (hn : 3 ≤ n) (h : ℝ → ℝ) : volume (shape n h) ≠ ⊤ := by
  haveI : Nonempty (Fin n) := ⟨⟨0,by omega⟩⟩
  obtain ⟨K,hK⟩ := exists_regular hn
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => h (normal i))
    Finset.univ_nonempty
  let r := |h (normal i)|+1
  have hr : 0 < r := by unfold r; positivity
  have hp := (geom hn).2.2.2
  have hs : shape n h ⊆ (r/apothem n) • K.pts := by
    rw [halfplanes hn hK,dilation _ _ _ (by positivity : 0 < r/apothem n),
      div_mul_cancel₀ _ hp.ne',← shape_const]
    intro x hx j
    exact (hx j).trans ((hi j (Finset.mem_univ _)).trans
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
  exact ne_of_lt ((measure_mono hs).trans_lt (K.compact.smul _).measure_lt_top)

lemma volume_limit (hn : 3 ≤ n) (h : ℝ → ℝ) :
    Tendsto (fun k => volume.real (shape n (enlarge n h k))) atTop
      (𝓝 (volume.real (shape n h))) := by
  have hp := (geom hn).2.2.2
  let S := fun k => shape n (enlarge n h k)
  have hm : Antitone S := by
    intro i j hij x hx k
    have hd : step j ≤ step i := by
      unfold step
      gcongr
    exact (hx k).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hd hp.le))
  have he : (⋂ k, S k) = shape n h := by
    ext x
    rw [mem_iInter]
    constructor
    · intro hx i
      have ht := (step_lim.mul_const (apothem n)).const_add (h (normal i))
      rw [zero_mul,add_zero] at ht
      exact ge_of_tendsto ht (Eventually.of_forall fun k => hx k i)
    · intro hx k i
      exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg (step_pos k).le hp.le))
  have ht := tendsto_measure_iInter_atTop (μ:=volume)
    (fun k => (shape_closed n (enlarge n h k)).measurableSet.nullMeasurableSet)
    hm ⟨0,shape_finite hn _⟩
  rw [he] at ht
  exact (ENNReal.tendsto_toReal (shape_finite hn _)).comp ht

end Polygon.CornerRate
