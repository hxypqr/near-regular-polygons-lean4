import Polygon.CapacityFrameVolume
import Polygon.CapacityRemovedIdentity
import Polygon.CapacityGradient

/-! Energy in the original Euclidean coordinates. The weak gradient can
be specified up to almost-everywhere equality throughout this file. -/
noncomputable section
namespace Polygon.Capacity.Side
open MeasureTheory Set Filter
open scoped ENNReal RealInnerProductSpace

def planeEnergy (g : Plane → Plane) : Measure Plane :=
  volume.withDensity (fun p => ENNReal.ofReal (‖g p‖^2))

variable {Ω : Type*} [MeasurableSpace Ω] {e : Plane → Ω} {g : Plane → Plane}
    {c v : Plane} {a b d : ℝ} {K : Body} {X Z : ℝ → ℝ → ℝ}

def residue (e : Plane → Ω) (g : Plane → Plane) (c v : Plane) (K : Body) (a b d : ℝ) :=
  ((planeEnergy g).restrict (cut c v K a b d)ᶜ).map e

lemma norm_axes (hv : ‖v‖ = 1) (x z : ℝ) :
    ‖x • turn v - z • v‖^2 = x^2 + z^2 := by
  have ht : ‖turn v‖^2 = ‖v‖^2 := by
    simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two,turn, add_comm]
  rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm,turn_orthogonal,mul_pow,mul_pow,ht,hv]
  simp [Real.norm_eq_abs]

lemma map_weight {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β}
    (hf : MeasurePreserving f μ ν) (he : MeasurableEmbedding f)
    (w : β → ℝ≥0∞) :
    (μ.withDensity (w ∘ f)).map f = ν.withDensity w := by
  ext s hs
  rw [Measure.map_apply hf.measurable hs,withDensity_apply _ (hf.measurable hs),
    withDensity_apply _ hs]
  exact (hf.restrict_preimage hs).lintegral_comp_emb he w

theorem plane_panel (hv : ‖v‖ = 1) (he : Measurable e)
    (hg : ∀ᵐ p ∂(volume.prod volume).restrict (removed (frame c v ⁻¹' K.pts) a b d),
      g (frame c v p) = X p.1 p.2 • turn v - Z p.1 p.2 • v) :
    (planeEnergy g).map e =
      physicalPanel (e ∘ frame c v) (frame c v ⁻¹' K.pts) (squared 1 X Z) a b d +
        residue e g c v K a b d := by
  obtain ⟨hm,hb⟩ := frame_volume c hv
  have hs := cut_meas c hv K a b d
  have hp := hm.restrict_preimage hs
  rw [cut_preimage c hv] at hp
  have hφ : (fun p => (coeff (squared 1 X Z) p : ℝ≥0∞)) =ᵐ[
      (volume.prod volume).restrict (removed (frame c v ⁻¹' K.pts) a b d)]
      (fun p => ENNReal.ofReal (‖g p‖^2)) ∘ frame c v := by
    filter_upwards [hg] with p hp'
    rw [Function.comp_apply,hp',norm_axes hv,coeff,squared,one_mul]
    rfl
  have hpart : ((planeEnergy g).restrict (cut c v K a b d)).map e =
      physicalPanel (e ∘ frame c v) (frame c v ⁻¹' K.pts) (squared 1 X Z) a b d := by
    rw [planeEnergy,restrict_withDensity hs,← map_weight hp hb,Measure.map_map he hm.measurable,
      physicalPanel,withDensity_congr_ae hφ]
  rw [← hpart,residue,← Measure.map_add _ _ he,Measure.restrict_add_restrict_compl hs]

end Polygon.Capacity.Side
