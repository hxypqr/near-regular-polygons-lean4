import Polygon.OrbitAngleCalibration
import Polygon.OrbitAngleLayer
import Polygon.OrbitAngleWeights

/-! # From a radially damped sector law to the polygon heat coefficient

The two integration variables are distances to the sector walls.
The determinant for these coordinates is sin δ where the opening
is π − δ. The radial damping is exp (−(cosh (2t) − 1) r²).
-/

noncomputable section
namespace Polygon
namespace CornerRate.Angle
open Real MeasureTheory Filter Topology Set Tangential Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def maximum (θ : ℝ) (ω : Construction.Pair) := support (bridge.path ω) θ

def survivor (δ θ : ℝ) := jointCDF bridge.μ (maximum θ) (maximum (θ+δ))

def exceed (δ θ : ℝ) := jointTail bridge.μ (maximum θ) (maximum (θ+δ))

def transform (δ θ t : ℝ) :=
  ∫ z, weight δ t z * survivor δ θ z ∂quadrant

/-- A single positive-parameter integral on the plane, with neither
a small-time expansion nor geometric or spectral data of a polygon. -/
def SectorLaw : Prop := ∀ δ ∈ Ioo 0 π, ∀ θ : ℝ, ∀ t > 0,
  transform δ θ t =
    sin δ * (π/(sinh (2*t) * (exp (2*(Angles.ratio δ*t)) - 1)))

lemma joint_integral (δ θ : ℝ) :
    Integrable (exceed δ θ) quadrant ∧ (∫ z, exceed δ θ z ∂quadrant) =
      ∫ ω, maximum θ ω * maximum (θ+δ) ω ∂bridge.μ := by
  haveI := bridge.prob
  exact layer_cake (support_measurable compact θ) (support_measurable compact (θ+δ))
    (fun ω => support_nonneg_of_origin (compact ω) (bridge.origin ω) θ)
    (fun ω => support_nonneg_of_origin (compact ω) (bridge.origin ω) (θ+δ))
    (joint_integrable (tail.mean compact) (tail.second compact) θ (θ+δ))

variable {δ t : ℝ}

lemma weighted_bound (hd : δ ∈ Ioo 0 π) (ht : 0 < t) (θ : ℝ) (z : ℝ × ℝ) :
    ‖weight δ t z * exceed δ θ z‖ ≤ ‖exceed δ θ z‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (weight_bound hd ht z)

lemma weighted_meas (δ θ t : ℝ) :
    AEStronglyMeasurable (fun z => weight δ t z * exceed δ θ z) quadrant :=
  (show Continuous (weight δ t) by unfold weight gaussian; fun_prop).aestronglyMeasurable.mul
    (joint_integral δ θ).1.aestronglyMeasurable

lemma weighted_limit (hd : δ ∈ Ioo 0 π) (θ : ℝ) :
    Tendsto (fun t => ∫ z, weight δ t z * exceed δ θ z ∂quadrant) (𝓝[>] 0)
      (𝓝 (∫ ω, maximum θ ω * maximum (θ+δ) ω ∂bridge.μ)) := by
  rw [← (joint_integral δ θ).2]
  refine tendsto_integral_filter_of_dominated_convergence (fun z => ‖exceed δ θ z‖)
    (Eventually.of_forall (weighted_meas δ θ)) ?_ (joint_integral δ θ).1.norm ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Eventually.of_forall (weighted_bound hd ht θ)
  · filter_upwards with z
    simpa only [one_mul] using (weight_lim δ z).mul_const (exceed δ θ z)

lemma transform_eq (hd : δ ∈ Ioo 0 π) (ht : 0 < t) (θ : ℝ) :
    transform δ θ t =
      (∫ z, weight δ t z * exceed δ θ z ∂quadrant) + (∫ z, weight δ t z ∂quadrant) -
        (∫ z, Angle.image δ t z ∂quadrant) - (∫ z, Angle.image δ t z ∂quadrant) := by
  haveI := bridge.prob
  have hi : Integrable (fun z => weight δ t z * exceed δ θ z) quadrant :=
    (joint_integral δ θ).1.norm.mono' (weighted_meas δ θ t)
      (Eventually.of_forall (weighted_bound hd ht θ))
  have hw := weight_int hd ht
  have hm := image_int hd ht
  have hm' : Integrable (fun z => Angle.image δ t z.swap) quadrant := hm.swap
  have he : ∀ᵐ z ∂quadrant, weight δ t z * survivor δ θ z =
      weight δ t z * exceed δ θ z + weight δ t z - Angle.image δ t z -
        Angle.image δ t z.swap := by
    have hpos : ∀ᵐ z ∂quadrant, z ∈ Ioi (0:ℝ) ×ˢ Ioi (0:ℝ) := by
      rw [quadrant,ray,Measure.prod_restrict]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hpos] with z hz
    have ha : weight δ t z.swap = weight δ t z := by
      simp only [weight,gaussian,Prod.fst_swap,Prod.snd_swap]; ring_nf
    have hj : exceed δ θ z = survivor δ θ z - 1 + exp (-2*z.1^2) + exp (-2*z.2^2) := by
      unfold exceed survivor maximum
      rw [joint_eq (support_measurable compact θ)
        (support_measurable compact (θ+δ)),tail θ _ hz.1,tail (θ+δ) _ hz.2]
    simp only [Angle.image,ha,hj,Prod.fst_swap]
    ring
  have h₁ : Integrable (fun z => weight δ t z * exceed δ θ z + weight δ t z) quadrant :=
    hi.add hw
  have h₂ : Integrable (fun z => weight δ t z * exceed δ θ z + weight δ t z -
      Angle.image δ t z) quadrant := h₁.sub hm
  unfold transform
  rw [integral_congr_ae he,integral_sub h₂ hm',integral_sub h₁ hm,
    integral_add hi hw,integral_prod_swap]

theorem SectorLaw.maxima (h : SectorLaw) (hd : δ ∈ Ioo 0 π) :
    ProjectionPair bridge δ := by
  intro θ
  have hs := sin_pos_of_pos_of_lt_pi hd.1 hd.2
  have he : Angles.ratio δ = π/(π-δ) := by
    rw [Angles.ratio,show 1-δ/π = (π-δ)/π by field_simp,inv_div]
  have hq : 0 < Angles.ratio δ := he.symm ▸ div_pos pi_pos (sub_pos.mpr hd.2)
  have ha : π/Angles.ratio δ = π-δ := by
    rw [he]
    field_simp [sub_pos.mpr hd.2]
  have hl := (finitePart_lim hq (cos δ / sin δ)).const_mul (sin δ)
  have hh : (∫ ω, maximum θ ω * maximum (θ+δ) ω ∂bridge.μ) =
      sin δ * (π*(Angles.ratio δ - 1/Angles.ratio δ)/12 + cos δ/sin δ/2) := by
    apply tendsto_nhds_unique (weighted_limit hd θ)
    apply hl.congr'
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht' := h δ hd θ t ht
    rw [transform_eq hd ht,weight_eval hd ht,image_eval hd ht] at ht'
    rw [finitePart,ha]
    linear_combination -ht'
  change (∫ ω, maximum θ ω * maximum (θ+δ) ω ∂bridge.μ) = _
  rw [hh,cornerValue]
  field_simp
  ring

theorem SectorLaw.classical (h : SectorLaw) : ClassicalPolygon :=
  classical_of_maxima fun _ hd => h.maxima hd

end CornerRate.Angle
end Polygon
