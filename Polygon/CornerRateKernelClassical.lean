import Polygon.CornerRateKernelGenerator
import Polygon.CornerRateKernelFree
import Polygon.CornerRateKernelSplice
import Polygon.CornerRateKernelSplit
import Polygon.CornerRateKernelLoss
import Polygon.CornerRateKernelInitial

/-! # Reproduction and classical testing for the explicit killed kernel -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open MeasureTheory Filter Topology Set Real Capacity.Dirichlet Tail.Physical
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel

theorem reproduces (K : Body) : Reproduces K :=
  Subdivision.reproduces (fun _ hs _ ht => split_survival K hs ht)

variable {K : Body}

lemma generator (u : functions K) : Generator u := ⟨free_limit u,free_bound u⟩

theorem test_derivative (u : functions K) (x : Plane) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ y, killed K s x y * u.val y)
      (∫ y, killed K t x y * Strict.lap u.val y) t :=
  (generator u).derivative (fun _ hr => mass_loss hr) (reproduces K) x ht

def weak_of_rows (w : ℝ → Plane → H K) (hr : Represents K w)
    (hb : ∀ᵐ x ∂(volume : Measure Plane), ∀ t : ℝ, 0 < t →
      ∃ C : ℝ, ∀ᶠ s in 𝓝 t, ‖w s x‖ ≤ C) : WeakRows K where
  row := w
  represents := hr
  weakHeat := weakHeat_of_tests w hr hb
    (fun u => Eventually.of_forall fun x _ ht => test_derivative u x ht)

end Polygon.CornerRate.Kernel
