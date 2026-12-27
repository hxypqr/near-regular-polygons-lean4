import Polygon.CornerRateKernelSquare
import Polygon.CornerRateKernelEndpoint
import Polygon.CornerRateKernelReproduces
import Polygon.CornerRateKernelSymmetry

/-! # From subdivision of pinned paths to the semigroup identity -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Topology Set Real Construction Erosion
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

def Subdivision (K : Body) : Prop :=
  ∀ s > 0, ∀ t > 0, ∀ x y : Plane,
    standard.real (survives K (s+t) x y) =
      ∫ v : Plane, standard.real (survives K s x (splitPoint s t x y v)) *
        standard.real (survives K t (splitPoint s t x y v) y)
        ∂(standard.map (fun p => planar p endpoint))

theorem Subdivision.reproduces {K : Body} (D : Subdivision K) : Reproduces K := by
  intro s hs t ht x y
  have hm : Measurable (splitPoint s t x y) := by unfold splitPoint; fun_prop
  have h₁ := (measurable_survival K s).comp (measurable_const (a := x) |>.prodMk hm)
  have h₂ := (measurable_survival K t).comp (hm.prodMk (measurable_const (a := y)))
  calc
    _ = ∫ z, killed K s x z * killed K t z y := by
      apply integral_congr_ae
      filter_upwards with z
      rw [killed_symm K t y z]
    _ = _ := by
      rw [split_integral K hs ht x y]
      unfold killed
      rw [D s hs t ht x y]
      exact congrArg (_ * ·) (endpoint_integral _ (h₁.mul h₂)).symm

end Polygon.CornerRate.Kernel
