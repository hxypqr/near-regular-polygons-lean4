import Polygon.SharpTruncateEnergy
import Polygon.CapacityCornerRegular
import Polygon.CapacityCornerInverse
import Polygon.CapacityHelmLipschitz
import Polygon.BridgeGroundSmooth

/-! # Eigenmodes in a genuine corner chart -/
noncomputable section
namespace Polygon.Sharp.Truncate
open Capacity Capacity.Dirichlet Filter Topology Metric Real MeasureTheory
open scoped RealInnerProductSpace

open Strict.Helm Set
variable {P : Body} (D : Basis P P P)

theorem smooth_mode (j : ℕ) :
    ∃ f : Plane → ℝ, (∀ᵐ p ∂volume, p ∈ interior P.pts → D.modes.u j p = f p) ∧
      ∀ S : Bessel.Chart, Corner.Fits P S → S.Classical f (eigen P j) := by
  let z := realize P (mode D j)
  have hz : z ∈ Strict.H0 P := pair_mem _
  have hw : Strict.Weak P z (eigen P j) := mode_weak D j
  have hΛ := (eigen_pos P j).le
  obtain ⟨L,hL⟩ := Strict.weak_lipschitz |eigen P j| 1
  obtain ⟨g,hg,he⟩ := hL hz hw le_rfl (mode_norm D j).le
  let f := prolong P g
  have hr : ∀ᵐ p ∂volume, p ∈ interior P.pts → z.1 p = f p := by
    filter_upwards [he] with p hp hi
    exact hp.trans (prolong_equal _ _ (interior_subset hi)).symm
  have hm : Corner.RegularMode P f L := by
    constructor
    · intro x hx y hy
      rw [show f x = g x from prolong_equal _ _ hx,show f y = g y from prolong_equal _ _ hy]
      exact hg x y
    exact fun p hp hn => (prolong_smooth hz hw hg.continuous he hΛ hp hn).of_le (by decide)
  refine ⟨f, ?_, ?_⟩
  · rw [← mode_scalar D j]
    exact hr
  intro S hS
  have hd := hS.smoothSides hm
    (Corner.zero_trace hz hm.lip.continuousOn hr hg.continuous he.symm)
  refine ⟨hd.continuous,hd.regular,hd.left,hd.right,?_⟩
  intro r h t ht
  exact Strict.local_helmholtz hz (fun _ hy => hw _ ((Strict.tests P).le_topologicalClosure hy))
    hr (hS.inside (S.point_mem_cut h ht)) (hd.regular _ h _ (Ioo_subset_Icc_self ht))

end Polygon.Sharp.Truncate
