import Polygon.BridgePointKernel
import Polygon.CapacityBesselBoundaryMode
import Polygon.CapacityCornerRegular
import Polygon.CapacityCornerTrace

/-! # Weak eigenfunction equations of the canonical pointwise representatives -/

noncomputable section
namespace Polygon
namespace CornerRate.Kernel
open MeasureTheory Real Filter Topology Set Tail.Physical Capacity Capacity.Dirichlet
open scoped RealInnerProductSpace

variable (K : Body)

def modePair (j : ℕ) : Strict.Pair := sqrt (eigen K j) • realize K (b K j).val

lemma modePair_H0 (j : ℕ) : modePair K j ∈ Strict.H0 K :=
  (Strict.H0 K).smul_mem _ (b K j).property

lemma modePair_scalar (j : ℕ) : (modePair K j).1 = e K j := rfl

lemma modePair_weak (j : ℕ) : ∀ y ∈ Strict.tests K,
    ⟪(modePair K j).2,y.2⟫ = eigen K j * ⟪(modePair K j).1,y.1⟫ := by
  intro y hy
  change ⟪sqrt (eigen K j) • ((modes K).b j).val.val,y.2⟫ =
    eigen K j * ⟪sqrt (eigen K j) • inclusion K ((modes K).b j).val,y.1⟫
  rw [real_inner_smul_left,real_inner_smul_left,(modes K).weak _ _ hy]
  ring

theorem modePair_ae (j : ℕ) : ⇑(modePair K j).1 =ᵐ[volume] pointMode K j := (pointMode_ae K j).symm

end CornerRate.Kernel

namespace SideKernel
open Set MeasureTheory Real Capacity CornerRate.Kernel

structure Extension (K : Body) (j : ℕ) (f : Plane → ℝ) : Prop where
  equal : EqOn f (pointMode K j) (interior K.pts)
  continuous : ContinuousOn f K.pts
  smooth : ∀ p ∈ K.pts, p ∉ K.pts.extremePoints ℝ → ContDiffAt ℝ 2 f p

variable {K : Body} {j : ℕ} {f : Plane → ℝ} {S : Bessel.Chart}

lemma Extension.represents (h : Extension K j f) :
    ∀ᵐ p ∂volume, p ∈ interior K.pts → (modePair K j).1 p = f p := by
  filter_upwards [modePair_ae K j] with p he hp
  exact he.trans (h.equal hp).symm

lemma Extension.zero (h : Extension K j f) : ∀ x ∈ frontier K.pts, f x = 0 :=
  Strict.continuous_trace (modePair_H0 K j) h.continuous h.represents

lemma Extension.classical (h : Extension K j f) (hs : Corner.Fits K S) :
    S.Classical f (eigen K j) := by
  have hh : ∀ r ∈ Ioo (0:ℝ) 1, ∀ t ∈ Icc 0 π, ContDiffAt ℝ 2 f (S.point r t) :=
    fun r hr t ht => h.smooth _ (hs.point (Ioo_subset_Icc_self hr) ht) (hs.not_extreme hr ht)
  refine ⟨h.continuous.mono hs.closed,hh,fun r hr => h.zero _ (hs.left r hr),
    fun r hr => h.zero _ (hs.right r hr),?_⟩
  intro r hr t ht
  exact Strict.local_helmholtz (modePair_H0 K j) (modePair_weak K j) h.represents
    (hs.inside (S.point_mem_cut hr ht)) (hh _ hr _ (Ioo_subset_Icc_self ht))

end SideKernel
end Polygon
