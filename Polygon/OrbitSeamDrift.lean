import Polygon.OrbitActualTrace
import Polygon.OrbitSeamField

/-! # Directional summation by parts at a geometric transition

A field may be nonsmooth in every other variable. Translations act on
a full local disk. The usual weight is 1 / (exp(i Δφ / h) - 1).
The test uses a pointwise bound after weighted finite differences. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set OrbitMark OrbitFactor Tail.Fan
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone
open scoped Classical
namespace Drift
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)]

def step (d : E) (u f : E → ℂ) (v : E) := (f v + u v * f v) - u (v+d) * f (v+d)

def residue (d : E) (u f : E → ℂ) (k : ℕ) := (step d u)^[k] f

omit [NormedSpace ℝ E] [MeasureSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] in
lemma step_phase (d : E) (u a p : E → ℂ) (v : E)
    (h : (1 + u v) * p v = u v * p (v+d)) :
    step d u (fun y => p y * a y) v =
      p (v+d) * (u v * a v - u (v+d) * a (v+d)) := by
  unfold step
  linear_combination a v * h

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem identity (d : E) (u f : E → ℂ) (hf : Integrable f) (n : ℕ)
    (hw : ∀ j < n, Integrable (fun v => u v * residue d u f j v)) :
    Integrable (residue d u f n) ∧ (∫ v, residue d u f n v) = ∫ v, f v := by
  induction n with
  | zero => exact ⟨hf,rfl⟩
  | succ n ih =>
    obtain ⟨ha,he⟩ := ih (fun j hj => hw j (by omega))
    have hb := hw n (by omega)
    let g := fun v => u v * residue d u f n v
    have hc : Integrable (fun v => g (v+d)) := hb.comp_add_right d
    have hd : residue d u f (n+1) = fun v => (residue d u f n v + g v) - g (v+d) :=
      Function.iterate_succ_apply' (step d u) n f
    rw [hd]
    refine ⟨(ha.add hb).sub hc,?_⟩
    have hg : Integrable g := hb
    have hi : Integrable (fun v => residue d u f n v + g v) := ha.add hg
    change (∫ v, (residue d u f n v + g v) - g (v+d)) = ∫ v, f v
    rw [integral_sub hi hc,integral_add ha hg,integral_add_right_eq_self,add_sub_cancel_right,he]

structure Patch (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasureSpace E] (q : ℝ) where
  field : ℝ → ℝ → E → ℂ
  d : ℝ → ℝ → E
  weight : ℝ → ℝ → E → ℂ
  N : ℕ
  bound : E → ℝ
  majorant : Integrable bound
  test : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    let f := field h s
    let u := weight h s
    let b := d h s
    Integrable f ∧ (∀ j < N, Integrable (fun v => u v * residue b u f j v)) ∧
      ∀ᵐ v, ‖residue b u f N v‖ ≤ bound v * h^q

omit [FiniteDimensional ℝ E] in
theorem Patch.rate {q : ℝ} (A : Patch E q) : Rate q (fun h s => ∫ v, A.field h s v) := by
  refine ⟨∫ v, A.bound v,?_⟩
  filter_upwards [A.test] with h hh s hs
  obtain ⟨ha,hb,hc⟩ := hh s hs
  have he := identity (A.d h s) (A.weight h s) _ ha A.N hb
  rw [← he.2,← integral_mul_const]
  exact norm_integral_le_of_norm_le (A.majorant.mul_const _) hc

end Drift
end Polygon.Transfer.NormalForm.Sectors
