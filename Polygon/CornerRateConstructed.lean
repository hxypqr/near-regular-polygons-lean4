import Polygon.CornerRateLocalMass
import Polygon.CornerRateUniqueAngle
import Polygon.CornerRateFromMeasure

/-! Construct the planar surface measure by weak limits. The mixed-area
integral and concentration on regular directions are conclusions.
Only the identification of the unit-disk coefficient with Hausdorff
perimeter is separate. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric
open scoped NNReal ENNReal

variable {X Y : Set Plane} {x : Plane} (D : Flux X)

lemma Flux.single_null (hX : Figure X) (hx : x ∈ X) :
    (D.μ : Measure ℝ) (singleContact X x) = 0 := by
  obtain ⟨C,hC⟩ := (pairing_limit disk_figure disk_figure).bddAbove_range
  have hb (r : ℝ) (hr : 0 < r) :
      (D.μ : Measure ℝ) (singleContact X x) ≤ ENNReal.ofReal (r*C) := by
    apply (measure_mono (single_local hX x hr)).trans
    rw [(local_mono X x r).measure_iUnion]
    apply iSup_le
    intro k
    apply D.open_le (local_open hX x r k)
    filter_upwards [(eventually_ge_atTop k).filter_mono D.refine] with m hm
    exact (mesh_local_mass hX hx hr k m hm).trans
      (mul_le_mul_of_nonneg_left (hC (mem_range_self m)) hr.le)
  have ht := ENNReal.tendsto_ofReal (step_lim.mul_const C)
  rw [zero_mul,ENNReal.ofReal_zero] at ht
  exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun k => hb _ (step_pos k))) bot_le

lemma Flux.regular (hX : Figure X) : ∀ᵐ θ ∂(D.μ : Measure ℝ), RegularNormal X θ := by
  rw [ae_iff]
  have hs : {θ | ¬ RegularNormal X θ} ⊆ ⋃ x ∈ nonsmooth X, singleContact X x :=
    fun θ h => by
      obtain ⟨x,hx,hh⟩ := bad_unique hX h
      exact mem_iUnion₂.mpr ⟨x,hx,hh⟩
  exact measure_mono_null hs (measure_biUnion_null_iff (countable_nonsmooth hX) |>.mpr
    fun x hx => D.single_null hX hx.1)

def Flux.surface (D : Flux X) (hX : Figure X) : AreaMeasure X where
  ν := D.μ
  finite := inferInstance
  regular := D.regular hX
  formula _ hY := D.formula hX hY

/-- Existence and normalization by the outer parallel body of radius one. -/
def Figure.areaMeasure (hX : Figure X) : AreaMeasure X :=
  (Classical.choice hX.flux).surface hX

theorem constructed_polynomial : AreaPolynomial := by
  intro X Y hx hy s hs
  have he := hx.areaMeasure.scale hy hs
  rw [crossArea,scale_area hs] at he
  linarith only [he]

def DiskPerimeter : Prop := ∀ K : Body, crossArea K.pts unitDisk = perimeter K

def constructed_law (h : DiskPerimeter) : MeasureLaw where
  measure _ hx := hx.areaMeasure
  total K := by
    have ht := (figure_body K).areaMeasure.formula _ disk_figure
    unfold surfaceIntegral unitDisk at ht
    simp_rw [unit_support] at ht
    rw [integral_const,smul_eq_mul,mul_one] at ht
    exact ht.trans (h K)

variable {Ω : Type} [MeasurableSpace Ω] {K : Body} {n : ℕ}

def constructed_geometry (hn : 3 ≤ n) (hK : Regular n K)
    (L : Law Ω) (hp : DiskPerimeter) (hc : ∀ ω, IsCompact (L.path ω))
    (ht : ProjectionTail L) (h : ClassicalPolygon) : Geometry n K Ω :=
  measure_geometry hn hK L (constructed_law hp) hc ht h

end Polygon.CornerRate
