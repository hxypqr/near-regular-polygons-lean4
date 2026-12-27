import Polygon.OrbitSpatialCoherentRadial
import Polygon.OrbitWordParamFamily

/-! # Uniform radial phase derivatives at and across zero scale -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Shear.Billiard.Angular Metric
open scoped ContDiff

abbrev Params := Plane × ℝ × ℝ

def modulation (p : Params) (u : Plane) :=
  Hexagon.Packet.phase (p.2.2 * bend p.1 p.2.1 u)

lemma modulation_smooth {p : Params} {u : Plane}
    (h : |p.2.1| * ‖u‖ < ‖p.1‖) :
    ContDiffAt ℝ ∞ (Function.uncurry modulation) (p,u) := by
  obtain ⟨hv,ht,hn⟩ := radial_regular h
  have h₁ : ContDiffAt ℝ ∞ (fun z : Params × Plane => z.1.1) (p,u) := by fun_prop
  have h₂ : ContDiffAt ℝ ∞ (fun z : Params × Plane => z.2) (p,u) := by fun_prop
  have h₃ : ContDiffAt ℝ ∞ (fun z : Params × Plane => z.1.2.1) (p,u) := by fun_prop
  have h₄ : ContDiffAt ℝ ∞ (fun z : Params × Plane => z.1.2.2) (p,u) := by fun_prop
  have hs : ContDiffAt ℝ ∞ (fun z : Params × Plane => radialSlope z.1.1 z.2) (p,u) :=
    ((((h₁.norm ℝ hv).inv (norm_ne_zero_iff.mpr hv)).smul h₁).inner ℝ h₂)
  have hd : ContDiffAt ℝ ∞ (fun z : Params × Plane =>
      radialDen z.1.1 z.1.2.1 z.2) (p,u) :=
    ((h₁.add (h₃.smul h₂)).norm ℝ ht).add ((h₁.norm ℝ hv).add (h₃.mul hs))
  have hb : ContDiffAt ℝ ∞ (fun z : Params × Plane =>
      bend z.1.1 z.1.2.1 z.2) (p,u) :=
    ((h₂.norm_sq ℝ).sub (hs.pow 2)).div hd hn.ne'
  change ContDiffAt ℝ ∞ (fun z : Params × Plane =>
    Complex.exp (↑(z.1.2.2 * bend z.1.1 z.1.2.1 z.2) * Complex.I)) (p,u)
  exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (h₄.mul hb)).mul
    contDiffAt_const).cexp

def bounded (r R : ℝ) : Set Params :=
  (closedBall 0 R ∩ {v : Plane | r ≤ ‖v‖}) ×ˢ (Icc (0:ℝ) (r/2) ×ˢ Icc (-R) R)

lemma bounded_compact (r R : ℝ) : IsCompact (bounded r R) :=
  ((isCompact_closedBall (0:Plane) R).inter_right
    (isClosed_le continuous_const continuous_norm)).prod (isCompact_Icc.prod isCompact_Icc)

lemma regular_of_mem {r R : ℝ} (hr : 0 < r) {p : Params} (hp : p ∈ bounded r R)
    {u : Plane} (hu : u ∈ closedBall (0:Plane) 1) :
    |p.2.1| * ‖u‖ < ‖p.1‖ := by
  rw [mem_closedBall,dist_zero_right] at hu
  rw [abs_of_nonneg hp.2.1.1]
  exact lt_of_le_of_lt (mul_le_of_le_one_right hp.2.1.1 hu)
    (lt_of_le_of_lt hp.2.1.2 ((half_lt_self hr).trans_le hp.1.2))

theorem modulation_jets {r : ℝ} (hr : 0 < r) (R : ℝ) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ bounded r R, ∀ u ∈ closedBall (0:Plane) 1,
      ‖iteratedFDeriv ℝ j (modulation p) u‖ ≤ M := by
  have hc := (bounded_compact r R).prod (isCompact_closedBall (0:Plane) 1)
  obtain ⟨M,hM⟩ := hc.exists_bound_of_continuousOn
    (f:=fun z => iteratedFDeriv ℝ j (modulation z.1) z.2)
    fun z hz => (smooth_partial_iterated
      (modulation_smooth (regular_of_mem hr hz.1 hz.2)) j).continuousAt.continuousWithinAt
  exact ⟨max M 0,le_max_right _ _,fun p hp u hu =>
    (hM (p,u) ⟨hp,hu⟩).trans (le_max_left _ _)⟩

end Polygon.Transfer.NormalForm.Sectors.Coherent
