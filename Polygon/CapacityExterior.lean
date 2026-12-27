import Polygon.CapacityFrameEnergy
import Polygon.CapacityCalculus

/-! The harmonic correction has the same weak gradient as the outer
eigenmode away from the inner body. This is a consequence of zero
extension, since the difference belongs to the inner form domain. -/
noncomputable section
namespace Polygon.Capacity
open MeasureTheory Set Filter Side
open scoped ENNReal

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℝ} {P : Pair H V x y} {ι : V →L[ℝ] H}
    {D : Calculus ι Ω W} {K : Body} {B : V → Plane → Plane} {e : Plane → Ω}

def Pair.outerMode (P : Pair H V x y) (j : ℕ) : V := x j • P.q (P.u j)

/-- L² representatives of gradients in the ambient disk, extended by zero. -/
structure PlanarGradient (D : Calculus ι Ω W) (e : Plane → Ω) (B : V → Plane → Plane) : Prop where
  density : ∀ w, D.density w = (planeEnergy (B w)).map e
  sub : ∀ u v, ∀ᵐ p ∂volume, B (u-v) p = B u p - B v p

def ZeroExtension (P : Pair H V x y) (B : V → Plane → Plane) (K : Body) : Prop :=
  ∀ w ∈ P.K, ∀ᵐ p ∂volume, p ∉ K.pts → B w p = 0

theorem PlanarGradient.outside (h : PlanarGradient D e B) (he : ZeroExtension P B K) (j : ℕ) :
    ∀ᵐ p ∂volume, p ∉ K.pts → B (P.missing j) p = B (P.outerMode j) p := by
  have hm : P.outerMode j - P.missing j ∈ P.K := by
    rw [Pair.outerMode,Pair.missing,smul_sub,sub_sub_cancel]
    exact P.K.smul_mem _ (P.k_mem _)
  filter_upwards [he _ hm,h.sub (P.outerMode j) (P.missing j)] with p hp hs
  intro hK
  exact (sub_eq_zero.mp (hs.symm.trans (hp hK))).symm

theorem PlanarGradient.panel {c v : Plane} {a b d : ℝ} {X Z : ℝ → ℝ → ℝ}
    (h : PlanarGradient D e B) (he : ZeroExtension P B K) (j : ℕ)
    (hm : Measurable e) (hv : ‖v‖ = 1)
    (hg : ∀ᵐ p ∂(volume.prod volume).restrict (removed (frame c v ⁻¹' K.pts) a b d),
      B (P.outerMode j) (frame c v p) = X p.1 p.2 • Side.turn v - Z p.1 p.2 • v) :
    D.density (P.missing j) =
      physicalPanel (e ∘ frame c v) (frame c v ⁻¹' K.pts) (squared 1 X Z) a b d +
      residue e (B (P.missing j)) c v K a b d := by
  rw [h.density]
  apply plane_panel hv hm
  have hs : MeasurableSet (removed (frame c v ⁻¹' K.pts) a b d) :=
    (measurableSet_Ioc.prod measurableSet_Ioc).diff
      (K.compact.isClosed.measurableSet.preimage (frame_cont ..).measurable)
  have ht := (frame_volume c hv).1.quasiMeasurePreserving.ae (h.outside he j)
  filter_upwards [hg,ae_restrict_mem hs,ae_restrict_of_ae ht] with p hp hp' h₁
  exact (h₁ hp'.2).trans hp

end Polygon.Capacity
