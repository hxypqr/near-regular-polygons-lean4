import Polygon.OrbitWordParamLocalDefectTest
import Polygon.OrbitWordParamOverlapSupport

/-! # A wave test requiring only pairwise propagation on spatial overlaps -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Hexagon.Packet.Spectral CornerRate.Kernel Capacity.Dirichlet
open scoped InnerProductSpace ContDiff

namespace DirichletMode

open Tail
namespace Branch
variable {K : Body} {a : Step} {j : ℕ} (V : Branch K a j)

/-- A quantitative estimate involving only local residuals and pairwise
comparison of local evolutions on overlap sources. -/
theorem pair_bound {η : ℝ} (h : ∀ t ∈ Set.Icc 0 a.dt,
    (∑ i, ‖V.defect t i‖) +
      (∑ i, ∑ k, ‖(V.T t i - V.T t k) (V.toPartition.fragment j i k)‖) ≤ η) :
    V.LocalBound η := by
  intro t ht
  refine ⟨0,?_⟩
  simp only [sub_zero,V.toPartition.compare j (V.T t)]
  refine (add_le_add (norm_sum_le _ _) ((norm_sum_le _ _).trans ?_)).trans (h t ht)
  exact Finset.sum_le_sum fun _ _ => norm_sum_le _ _

/-- Exact if the two local models evolve every local overlap datum
identically and solve the local second-order equation. -/
theorem exact_bound (hw : ∀ t ∈ Set.Icc 0 a.dt, ∀ i, V.defect t i = 0)
    (hc : ∀ t ∈ Set.Icc 0 a.dt, ∀ i k,
      agree K (V.toPartition.overlap i k) (V.T t i) (V.T t k)) :
    V.LocalBound 0 := by
  apply V.pair_bound
  intro t ht
  have he (i k) : (V.T t i - V.T t k) (V.toPartition.fragment j i k) = 0 := by
    rw [_root_.sub_apply]
    exact sub_eq_zero.mpr (V.toPartition.on_overlap j (hc t ht i k))
  simp only [hw t ht,he,norm_zero,Finset.sum_const_zero,zero_add,le_refl]

theorem local_wave {A : LocalStep K} (h : V.Ends A)
    (hv : V.velocity 0 = -((speed K j:ℂ) * Complex.I) • basis K j)
    (hw : ∀ t ∈ Set.Icc 0 a.dt, ∀ i, V.defect t i = 0)
    (hc : ∀ t ∈ Set.Icc 0 a.dt, ∀ i k,
      agree K (V.toPartition.overlap i k) (V.T t i) (V.T t k)) :
    A.LocalWave j a 0 := by
  refine ⟨V,0,h,le_rfl,V.exact_bound hw hc,?_⟩
  rw [mismatch,hv,neg_smul,neg_add_cancel,norm_zero,mul_zero,add_zero]

end Branch

end DirichletMode

end Polygon.Transfer.NormalForm
