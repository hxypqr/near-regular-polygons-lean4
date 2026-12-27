import Polygon.CapacityTraceTest
import Polygon.CapacityThin

/-! From the energy on a side patch to its limiting measure. First use
positivity to bound the normalized areas. This supplies the Lipschitz
control for the cutoff test. Harmonicity then removes the inner part of
the patch and the normal field can be replaced by its boundary limit. -/
noncomputable section
namespace Polygon.Capacity
open Filter Side Set MeasureTheory
open scoped Topology

variable {H V Ω W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {x y : ℕ → ℕ → ℝ} {P : ∀ i, Pair H V (x i) (y i)} {C : CompactInput P}
    {D : Calculus C.inclusion Ω W} {f : ℕ → ℝ → ℝ} {q : ℝ → ℝ} {η : Measure ℝ}

/-- The graph f has physical height. The measured energy of a patch
splits into the energy of the removed strip and a nonnegative
contribution z from the inner domain. -/
structure PhysicalSide (D : Calculus C.inclusion Ω W) (f : ℕ → ℝ → ℝ)
    (q : ℝ → ℝ) (η : Measure ℝ) : Prop where
  contact : Contact f
  thin : ∀ a b, 0 < a → a < b → b < 1 → TendstoUniformlyOn f (fun _ => 0) atTop (Icc a b)
  patch : ∀ a b, 0 < a → a < b → b < 1 →
    ∃ (G : ℕ → ℝ → ℝ → ℝ) (z : ℕ → ℝ), Side.Field G (fun x => q (fold x)) a b ∧
      (∀ᶠ i in atTop, 0 ≤ z i) ∧ TraceTest D f z ∧
      Tendsto (fun i => (stripEnergy (G i) (f i) a b + z i) / (P i).energy 0)
        atTop (𝓝 (η.real (Ioc a b)))

namespace PhysicalSide

theorem graph (H : PhysicalSide D f q η) (hq : Hinge.Weight q)
    (he : ∀ i, 0 < (P i).energy 0) :
    Graph (normalized f (fun i => (P i).energy 0)) := by
  have hc := H.contact.normalize he
  refine ⟨?_,hc.touch⟩
  intro r hr hre
  have ha : 0 < edge-r := sub_pos.mpr hre
  have hb : edge+r < 1 := by unfold edge at hre ⊢; linarith
  have hab : edge-r < edge+r := by linarith
  obtain ⟨G,z,hG,hz,_,ht⟩ := H.patch _ _ ha hab hb
  have hu : ∀ᶠ i in atTop, stripEnergy (G i) (f i) (edge-r) (edge+r) / (P i).energy 0 ≤
      η.real (Ioc (edge-r) (edge+r)) + 1 := by
    filter_upwards [hz,ht.eventually_lt_const (lt_add_one _)] with i hi hti
    exact (div_le_div_of_nonneg_right (le_add_of_nonneg_right hi) (he i).le).trans hti.le
  obtain ⟨M,hM⟩ := area_bound H.contact he ha hab hb hq hG (H.thin _ _ ha hab hb) hu
  refine ⟨M,?_⟩
  filter_upwards [hM,hc.interior _ hr hre,hc.compact ha hab hb] with i hi hconv hcont
  exact ⟨hconv.1,hconv.2,hcont.1.intervalIntegrable_of_Icc hab.le,hi⟩

theorem identify (H : PhysicalSide D f q η) (hq : Hinge.Weight q)
    (he : ∀ i, 0 < (P i).energy 0)
    (hzero : Tendsto (fun i => (P i).energy 0) atTop (𝓝 0)) :
    StripMass q (normalized f (fun i => (P i).energy 0)) η := by
  intro a b ha hab hb
  obtain ⟨G,z,hG,_,hT,ht⟩ := H.patch a b ha hab hb
  apply area_limit H.contact he ha hab hb hq hG (H.thin _ _ ha hab hb)
  have hl := ht.sub ((hT.cutoff he (H.graph hq he)).small he hzero)
  simpa only [add_div,add_sub_cancel_right,sub_zero] using hl

end PhysicalSide
end Polygon.Capacity
