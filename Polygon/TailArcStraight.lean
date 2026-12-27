import Polygon.TailArcConstant
import Polygon.TailArcGeometry

/-! # Marked heat arcs from the geometric side data alone

The time-independent corner term is smooth by the uniform approximation
argument. All derivative bounds are obtained from the physical resolvent,
the area and the perimeter of the marked polygon. -/
noncomputable section
namespace Polygon.Tail
open Filter Set Topology OrbitMark OrbitFactor MeasureTheory CornerRate Erosion
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body} {a C : ℝ}
    {Ξ : Type} [MeasurableSpace Ξ] {L : Law Ξ}

theorem arc_straight (hn : 3 ≤ n) (hR : Regular n R) (B : Motion L) (ha : 0 < a) :
    ∀ᶠ x in 𝓝 (0 : space n),
      Nonempty (Sides L (path hn hR x) n a C) → Nonempty (Straight L hn hR x a C) := by
  filter_upwards [shape_terms hn hR] with x hx he
  obtain ⟨D⟩ := he
  obtain ⟨b,hb,hba⟩ := exists_between (sq_pos_of_pos ha)
  obtain ⟨A,hA⟩ := D.model.bridge_error B ha hb hba
  have hg : ContDiffOn ℝ ∞ D.model.constant (Icc 0 1) :=
    Arc.smooth_constant hx (A:=A) hb hA
  have hd : Quadratic D.model.residual := hx.sub_fixed hg
  refine ⟨⟨D,fun k _ => ⟨area_regular hn hR x k,Fan.perimeter_regular hn hR x k,
    contDiffOn_infty.mp hg k 0 (left_mem_Icc.mpr zero_le_one)⟩,?_⟩⟩
  intro j
  obtain ⟨M,_,hM⟩ := hd (j+1)
  refine ⟨2,M,?_⟩
  filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with t ht
  simpa only [Nat.cast_add,Nat.cast_one] using hM t ht

end Polygon.Tail
