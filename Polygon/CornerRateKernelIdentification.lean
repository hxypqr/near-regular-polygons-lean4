import Polygon.CornerRateKernelComposition
import Polygon.CornerRateKernelLocal

/-! A local weak Dirichlet kernel and a pointwise identification of its
diagonal with survival imply the integrated bridge law. Neither a spectral
expansion, a composition law, nor a trace identity is assumed. -/

noncomputable section
namespace Polygon.CornerRate.Kernel
open Set MeasureTheory Filter Topology Real Tail.Physical
open scoped RealInnerProductSpace
attribute [local instance] Construction.realSpace Construction.realBorel pathSpace pathBorel
open Construction Erosion

structure LocalKernel (K : Body) extends Flow K where
  kernel : ℝ → Plane → Plane → ℝ
  version : ∀ t > 0, ∀ x, kernel t x =ᵐ[volume] ⇑(embed K (row t x))
  continuous_row : ∀ t > 0, ∀ x, Continuous (kernel t x)
  continuous_test : ∀ t > 0, ∀ v : H K,
    Continuous (fun y => ⟪embed K v,embed K (row t y)⟫)
  identify : ∀ s > 0, ∀ᵐ x ∂(volume : Measure Plane),
    stay K s x = (4*π*(s^2/2))*kernel (s^2/2) x x

variable {K : Body}

theorem LocalKernel.half (P : LocalKernel K) {t : ℝ} (ht : 0 < t)
    {x : Plane} (hx : Good P.toFlow x) :
    P.kernel t x = fun y =>
      ⟪embed K (P.row (t/2) x),embed K (P.row (t/2) y)⟫ :=
  (Continuous.ae_eq_iff_eq volume (P.continuous_row t ht x)
    (P.continuous_test (t/2) (half_pos ht) (P.row (t/2) x))).mp
    ((P.version t ht x).trans (half_identity P.toFlow hx ht))

theorem LocalKernel.expansion (P : LocalKernel K) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ x ∂(volume : Measure Plane), HasSum (fun j => term K t j x) (P.kernel t x x) := by
  filter_upwards [P.toFlow.coefficients] with x hx
  rw [P.half ht hx]
  exact diagonal_series P.toFlow hx ht

def Identification : Prop := ∀ K, Nonempty (LocalKernel K)

theorem Identification.localExpansion (D : Identification) : LocalExpansion := by
  intro K s hs
  obtain ⟨P⟩ := D K
  filter_upwards [P.identify s hs,P.expansion (show 0 < s^2/2 by positivity)] with x hx he
  exact hx.trans (congrArg (fun z => (4*π*(s^2/2))*z) he.tsum_eq.symm)

theorem Identification.diagonal (D : Identification) : HeatDiagonal :=
  D.localExpansion.diagonal

def Identification.geometry (D : Identification)
    {n : ℕ} (hn : 3 ≤ n) (hK : Regular n K) (hp : ClassicalPolygon) :
    Geometry n K Construction.Pair :=
  standardGeometry hn hK D.diagonal hp

end Polygon.CornerRate.Kernel
