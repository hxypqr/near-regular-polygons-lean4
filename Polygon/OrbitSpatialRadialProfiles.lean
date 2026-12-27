import Polygon.OrbitSpatialRadialGeometry
import Polygon.OrbitSpatialRadialMasked

/-! # Mixed and double-corner phases under the same change of variables -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Radial
open Real Set Filter Topology MeasureTheory Metric
open Cone Cone.Slab.Slice
open scoped ContDiff


open Shear.Billiard Angular CornerRate.Sector.Radial

abbrev Inputs := Plane × Plane × Plane × ℝ × ℝ × ℝ × ℝ
def mixedProfile : Inputs → Marked := fun t =>
  ((coneLeg (dist t.2.1 t.1) t.2.2.2.1 t.2.2.2.2.1,flatLeg t.1 t.2.1 t.2.2.1,
    t.2.2.2.2.2.1,t.2.2.2.2.2.2),t.1,t.2.1)

lemma continuous_mixed : Continuous mixedProfile := by
  unfold mixedProfile coneLeg flatLeg
  fun_prop

abbrev Twins := Plane × Plane × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
def twinProfile : Twins → Marked := fun t =>
  ((coneLeg (dist t.2.1 t.1) t.2.2.1 t.2.2.2.1,
    coneLeg (dist t.2.1 t.1) t.2.2.2.2.1 t.2.2.2.2.2.1,
    t.2.2.2.2.2.2.1,t.2.2.2.2.2.2.2),t.1,t.2.1)

lemma continuous_twins : Continuous twinProfile := by
  unfold twinProfile coneLeg
  fun_prop

theorem cone_cone {r s b : ℝ} (hr : 0 < r) (hs : 0 < s) (hb : 0 < b) :
    Transverse (coneLeg r s 1,coneLeg r b 1,1,1) 0 := by
  refine ⟨cone_positive hr hs,cone_positive hr hb,one_ne_zero,one_ne_zero,?_⟩
  simp only [p,q,one_mul,speed_cone hr hs,speed_cone hr hb]
  exact (add_pos hr hr).ne'

def Bounds {Z : Type} [MetricSpace Z] (g : Z → Marked) (z : Z) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ d : ℝ, ∀ hd : 0 < d, d ≤ ε →
    ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
    ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ w ∈ closedBall z ε,
      ∀ T T' : ℝ, ‖rayIntegral W V hd f T T' h (g w)‖ ≤ C*h^k

lemma bounds_of_continuous {Z : Type} [MetricSpace Z] {z : Z} {g : Z → Marked}
    (hc : Continuous g) (hz : Transverse (g z).1 0) : Bounds g z := by
  obtain ⟨a,ha,he⟩ := ray_decay (z:=g z) hz
  obtain ⟨b,hb,hb'⟩ := nhds_basis_closedBall.mem_iff.mp
    ((hc.tendsto z) (closedBall_mem_nhds _ ha))
  refine ⟨min a b,lt_min ha hb,fun d hd hl W V f hf k => ?_⟩
  obtain ⟨C,hC,ht⟩ := he d hd (hl.trans (min_le_left _ _)) W V f hf k
  exact ⟨C,hC,fun h hh w hw => ht h hh (g w)
    (hb' (closedBall_subset_closedBall (min_le_right _ _) hw))⟩

theorem mixed_bounds {c y b : Plane} {s : ℝ} (hr : y ≠ c) (hs : 0 < s) (hb : y ≠ b)
    (hv : 0 < deriv (fun u : ℝ => broken c b (y + u • unitDir (y-c))) 0) :
    Bounds mixedProfile (c,y,b,s,1,1,1) :=
  bounds_of_continuous continuous_mixed (cone_flat hr hs hb hv)

theorem twin_bounds {c y : Plane} {s b : ℝ} (hr : y ≠ c) (hs : 0 < s) (hb : 0 < b) :
    Bounds twinProfile (c,y,s,1,b,1,1,1) :=
  bounds_of_continuous continuous_twins (cone_cone (dist_pos.mpr hr) hs hb)

end Polygon.Transfer.NormalForm.Sectors.Radial

