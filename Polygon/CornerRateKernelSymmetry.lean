import Polygon.CornerRateKernelSymmetryScalar
import Polygon.CornerRateKernelSandwich

/-! Reversibility of the planar Brownian bridge and symmetry of the killed kernel. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Real
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Erosion

namespace Reversal

def reversePair : Construction.Pair → Construction.Pair := Prod.map reverseScalar reverseScalar

theorem preserving : MeasurePreserving reversePair standard standard := by
  haveI := standardReal_spec.gaussian
  exact scalar_preserving.prod scalar_preserving

lemma planar_reversed (p : Construction.Pair) (u : T) :
    planar (reversePair p) u = planar p (flipTime u) - planar p endpoint := by
  change xy (p.1 (flipTime u) - p.1 endpoint) (p.2 (flipTime u) - p.2 endpoint) =
    xy (p.1 (flipTime u)) (p.2 (flipTime u)) - xy (p.1 endpoint) (p.2 endpoint)
  unfold xy
  module

/-- Applying the increment reversal once puts any path in the subspace
of paths vanishing at zero. On that subspace it reverses the pinned path. -/
lemma pin_twice (p : Construction.Pair) (u : T) :
    pin (planar (reversePair (reversePair p))) u =
      pin (planar (reversePair p)) (flipTime u) := by
  have hzero : planar (reversePair p) (flipTime endpoint) = 0 := by
    rw [planar_reversed, flip_twice, sub_self]
  change planar (reversePair (reversePair p)) u -
      u.val • planar (reversePair (reversePair p)) endpoint =
    planar (reversePair p) (flipTime u) - (flipTime u).val • planar (reversePair p) endpoint
  rw [planar_reversed (reversePair p), planar_reversed (reversePair p), hzero, flipTime_val]
  module

def reversePath (γ : BridgePath) : BridgePath :=
  ⟨fun u => γ (flipTime u), γ.continuous.comp flip_cont⟩

theorem bridge_reversal :
    MeasurePreserving reversePath (standard.map (pin ∘ planar)) (standard.map (pin ∘ planar)) := by
  have hr := preserving.measurable
  have hm := (continuous_pin.comp planar.continuous).measurable
  have hf : Continuous reversePath := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : BridgePath × T => z.1 (flipTime z.2))
    fun_prop
  have he : reversePath ∘ ((pin ∘ planar) ∘ reversePair) =
      (pin ∘ planar) ∘ (reversePair ∘ reversePair) := by
    funext p
    ext u : 1
    exact (pin_twice p u).symm
  refine ⟨hf.measurable, ?_⟩
  conv_lhs => rw [← preserving.map_eq]
  rw [Measure.map_map hm hr, Measure.map_map hf.measurable (hm.comp hr), he,
    ← Measure.map_map hm (hr.comp hr), ← Measure.map_map hr hr, preserving.map_eq,
    preserving.map_eq]

private lemma interpolation (x y : Plane) (u : T) :
    x + u.val • (y - x) = y + (flipTime u).val • (x - y) := by
  rw [flipTime_val]
  module

private lemma survives_rev (K : Body) (t : ℝ) (x y : Plane) :
    reversePair ⁻¹' (reversePair ⁻¹' survives K t x y) = reversePair ⁻¹' survives K t y x := by
  ext p
  simp only [mem_preimage, survives, mem_setOf_eq, pin_twice, interpolation x y]
  constructor
  · intro h u
    simpa only [flip_twice] using h (flipTime u)
  · intro h u
    exact h (flipTime u)

theorem survives_measure (K : Body) (t : ℝ) (x y : Plane) :
    standard (survives K t x y) = standard (survives K t y x) := by
  have hs (z w : Plane) : MeasurableSet (survives K t z w) :=
    ((open_survives K t).preimage (continuous_const.prodMk continuous_id :
      Continuous fun p : Construction.Pair => ((z,w), p))).measurableSet
  rw [← preserving.measure_preimage (hs x y).nullMeasurableSet,
    ← preserving.measure_preimage ((hs x y).preimage preserving.measurable).nullMeasurableSet,
    survives_rev, preserving.measure_preimage (hs y x).nullMeasurableSet]

end Reversal

theorem killed_symm (K : Body) (t : ℝ) (x y : Plane) :
    killed K t x y = killed K t y x := by
  unfold killed Measure.real
  rw [dist_comm x y, Reversal.survives_measure K t x y]

end Polygon.CornerRate.Kernel
