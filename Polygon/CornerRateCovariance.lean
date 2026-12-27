import Polygon.CornerRateBounds

/-! The two-direction support moment and the corner coefficient.
In each gap the two adjacent supporting lines contribute a quadratic
expression in their support numbers. Its mean only involves one
off-diagonal second moment and two diagonal second moments. -/

noncomputable section
namespace Polygon.CornerRate
open Set MeasureTheory Real Filter Topology Tangential Erosion

variable {Ω : Type} [MeasurableSpace Ω] {L : Law Ω} {K : Body} {n : ℕ}
  {δ θ : ℝ} {H : Set Plane}

def cornerValue (δ : ℝ) :=
  2*π*((Angles.ratio δ - 1/Angles.ratio δ)/24)

/-- Raw joint moment of the two projection maxima. The parameter
is the angle between the projections, in radians. -/
def ProjectionPair (L : Law Ω) (δ : ℝ) : Prop :=
  ∀ θ : ℝ, (∫ ω, support (L.path ω) θ * support (L.path ω) (θ+δ) ∂L.μ) =
    cos δ/2 + sin δ * cornerValue δ

def gapArea (δ a b : ℝ) :=
  (a*b - (a^2+b^2)*cos δ/2) / sin δ

def gapSample (H : Set Plane) (θ δ : ℝ) :=
  gapArea δ (support H θ) (support H (θ+δ))

lemma joint_integrable (hm : ProjectionMean L) (h₂ : ProjectionSecond L) (θ φ : ℝ) :
    Integrable (fun ω => support (L.path ω) θ * support (L.path ω) φ) L.μ := by
  refine ((h₂.integrable θ).add (h₂.integrable φ)).mono'
    (((hm.integrable θ).aemeasurable.mul (hm.integrable φ).aemeasurable).aestronglyMeasurable) ?_
  filter_upwards with ω
  let x := support (L.path ω) θ
  let y := support (L.path ω) φ
  change ‖x*y‖ ≤ x^2 + y^2
  rw [Real.norm_eq_abs,abs_le]
  constructor <;> nlinarith [sq_nonneg (x+y),sq_nonneg (x-y)]

lemma gap_integrable (hm : ProjectionMean L) (h₂ : ProjectionSecond L) (θ δ : ℝ) :
    Integrable (fun ω => gapSample (L.path ω) θ δ) L.μ :=
  ((joint_integrable hm h₂ θ (θ+δ)).sub
    ((((h₂.integrable θ).add (h₂.integrable (θ+δ))).mul_const (cos δ)).div_const 2)).div_const _

theorem gap_expected (hm : ProjectionMean L) (h₂ : ProjectionSecond L)
    (hd : δ ∈ Ioo 0 π) (hp : ProjectionPair L δ) (θ : ℝ) :
    (∫ ω, gapSample (L.path ω) θ δ ∂L.μ) = cornerValue δ := by
  have hi₁ := h₂.integrable θ
  have hi₂ := h₂.integrable (θ+δ)
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  have hi : Integrable (fun ω => support (L.path ω) θ ^ 2 + support (L.path ω) (θ+δ) ^ 2)
      L.μ := hi₁.add hi₂
  unfold gapSample gapArea
  rw [integral_div,integral_sub (joint_integrable hm h₂ θ (θ+δ))
    ((hi.mul_const (cos δ)).div_const 2),integral_div,integral_mul_const,
    integral_add hi₁ hi₂,hp θ,h₂ θ,h₂ (θ+δ)]
  field_simp
  ring

def fanSum {m : ℕ} (start gap : Fin m → ℝ) (H : Set Plane) :=
  ∑ i, gapSample H (start i) (gap i)

lemma fan_integrable (hm : ProjectionMean L) (h₂ : ProjectionSecond L)
    (start gap : Fin n → ℝ) :
    Integrable (fun ω => fanSum start gap (L.path ω)) L.μ :=
  integrable_finsetSum _ (fun _ _ => gap_integrable hm h₂ _ _)

theorem fan_expected (hm : ProjectionMean L) (h₂ : ProjectionSecond L)
    (start gap : Fin n → ℝ)
    (hd : ∀ i, gap i ∈ Ioo 0 π) (hp : ∀ i, ProjectionPair L (gap i)) :
    (∫ ω, fanSum start gap (L.path ω) ∂L.μ) =
      2*π * ∑ i, (Angles.ratio (gap i) - 1/Angles.ratio (gap i))/24 := by
  unfold fanSum
  rw [integral_finsetSum _ (fun _ _ => gap_integrable hm h₂ _ _),Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => gap_expected hm h₂ (hd i) (hp i) _

private def frac (δ a b : ℝ) := a * ((b-a*cos δ)/sin δ) / 2

private lemma frac_add (δ a b : ℝ) :
    frac δ a b + frac δ b a = gapArea δ a b := by
  unfold frac gapArea
  ring

/-- Collect the two contributions at each vertex instead of grouping
the summands by side. -/
theorem regular_outer_fan (hn : 3 ≤ n) (hc : IsCompact H) (hne : H.Nonempty) :
    volume.real (outer n H) = fanSum (normal (n:=n)) (fun _ => turn n) H := by
  haveI : NeZero n := ⟨by omega⟩
  let u := fun i : Fin n => support H (normal i)
  have hp (i : Fin n) : support H (normal i + turn n) = u (i+1) := by
    rcases next_normal hn i with he|he
    · rw [he]
    rw [he,support_periodic H]
  have hm (i : Fin n) : support H (normal i - turn n) = u (i-1) := by
    rcases prev_normal hn i with he|he
    · rw [he]
    rw [he,(support_periodic H).sub_eq]
  have hf (i : Fin n) : support H (normal i) * width (support H) i / 2 =
      frac (turn n) (u i) (u (i+1)) + frac (turn n) (u i) (u (i-1)) := by
    unfold width edgeWidth edgeOffset frac
    rw [hp,hm,mul_add,add_div]
  have hshift : (∑ i : Fin n, frac (turn n) (u i) (u (i-1))) =
      ∑ i : Fin n, frac (turn n) (u (i+1)) (u i) := by
    simpa only [Equiv.coe_addRight,add_sub_cancel_right] using
      (Equiv.sum_comp (Equiv.addRight (1:Fin n))
        (fun i => frac (turn n) (u i) (u (i-1)))).symm
  rw [outer_area_formula hn hc hne,areaForm,Finset.sum_div]
  simp_rw [hf]
  rw [Finset.sum_add_distrib,hshift,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [frac_add,gapSample,hp]

lemma regular_corner_value (hn : 3 ≤ n) :
    (n:ℝ) * cornerValue (turn n) = (2*π/12)*(Angles.target n+1) := by
  have he : Angles.ratio (turn n) = Angles.target n := by
    rw [Angles.ratio,show turn n / π = 2/(n:ℝ) by unfold turn; field_simp,
      ← Angles.target_angle hn,sub_sub_cancel,one_div,inv_inv]
  have h := Angles.gap_heat (turn_mem hn).2
  have hp := (turn_mem hn).1
  unfold cornerValue
  rw [show (Angles.ratio (turn n) - 1 / Angles.ratio (turn n)) / 24 =
    (Angles.ratio (turn n) - 1 / Angles.ratio (turn n)) / 2 / 12 by ring,← h,he]
  field_simp
  linear_combination (Angles.target n + 1) * turn_mul hn

theorem regular_outer_expected (hn : 3 ≤ n) (hc : ∀ ω, IsCompact (L.path ω))
    (hm : ProjectionMean L) (h₂ : ProjectionSecond L) (hp : ProjectionPair L (turn n)) :
    (∫ ω, volume.real (outer n (L.path ω)) ∂L.μ) = (2*π/12)*(Angles.target n+1) := by
  simp_rw [fun ω => regular_outer_fan hn (hc ω) ⟨_,L.origin ω⟩]
  rw [fan_expected hm h₂ _ _ (fun _ => turn_mem hn) (fun _ => hp),← regular_corner_value hn]
  simp [cornerValue]
  ring

end Polygon.CornerRate
