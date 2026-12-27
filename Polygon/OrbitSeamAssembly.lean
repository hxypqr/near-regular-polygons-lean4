import Polygon.OrbitSeamField
import Polygon.OrbitSeamRapid

/-! # Finite assembly before integrating in the cut variables
The only identity of densities is almost everywhere and precedes
integration. Noncritical charts may have arbitrary fixed power losses. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Longitudinal CornerPlan Coherent.Moving Metric
open scoped Classical ContDiff
variable {n k r : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {x : space n} {U : ∀ c : Y.Center, c.Box}

namespace Seam

def place {j k : ℕ} (e : j = k) (g : CycleSpace j → ℂ) : CycleSpace k → ℂ :=
  e ▸ g

lemma place_ok {j k : ℕ} (e : j = k) {g : CycleSpace j → ℂ} (h : Integrable g) :
    Integrable (place e g) ∧ (∫ v, place e g v) = ∫ v, g v := by
  subst k
  exact ⟨h,rfl⟩

variable {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {q t : ℕ} {A : Fin q → Y.Piece U x r}
    {g : ℝ → ℝ → CycleSpace S.degree → ℂ}

structure Assembly {Y : Mesh P} {U : ∀ c : Y.Center, c.Box} {x : space n} {r q : ℕ}
    {S : Window.Schedule (P.n+1)} (w : Y.SlotWord S) (A : Fin q → Y.Piece U x r)
    (g : ℝ → ℝ → CycleSpace S.degree → ℂ) where
  same : ∀ i, (A i).c.S = S ∧ HEq (A i).c.w w
  t : ℕ
  other : Fin t → FastPatch.Patch (CycleSpace S.degree)
  cover : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
    ∃ (D : ∀ i, Disk (h • s • x) (domain hn hR x h s) S.degree
          (place (congrArg Window.Schedule.degree (same i).1) ((A i).field h s)))
      (M : ∀ j, Disk (h • s • x) (domain hn hR x h s) S.degree ((other j).field h s)),
    ∀ᵐ v ∂volume, g h s v = (∑ i, (D i).sum v) + ∑ j, (M j).sum v

theorem Assembly.estimate (B : Assembly w A g) (β : ℝ) :
    Rate β (fun h s => (∫ v, g h s v) - ∑ i, (A i).mass h s) := by
  letI : Measure.IsAddHaarMeasure (volume : Measure (CycleSpace S.degree)) := by
    let μ : Measure (Fin (S.degree+1) → Plane) := volume
    let ν : Measure (Fin (S.degree+1) → ℝ) := volume
    change Measure.IsAddHaarMeasure (μ.prod ν)
    letI : Measure.IsAddHaarMeasure μ :=
      Measure.pi.isAddHaarMeasure (fun _ : Fin (S.degree+1) => (volume : Measure Plane))
    letI : Measure.IsAddHaarMeasure ν := isAddHaarMeasure_volume_pi _
    exact Measure.prod.instIsAddHaarMeasure _ _
  have he := Rate.sum Finset.univ
    (fun j h s => ∫ v, (B.other j).field h s v) (fun j _ => (B.other j).rapid β)
  obtain ⟨C,hC⟩ := he
  refine ⟨C,?_⟩
  filter_upwards [hC,B.cover,eventually_all.mpr (fun i => (A i).integrable),
    eventually_all.mpr (fun j => (B.other j).integrable)] with h hh hd ha hb s hs
  obtain ⟨D,M,heq⟩ := hd s hs
  have h₁ (i) : Integrable (D i).sum ∧ (∫ v, (D i).sum v) = (A i).mass h s := by
    obtain ⟨h₀,eq⟩ := place_ok (congrArg Window.Schedule.degree (B.same i).1) (ha i s hs)
    obtain ⟨hu,hv⟩ := (D i).exact_sum h₀
    exact ⟨hu,hv.trans (eq.trans ((A i).integral h s))⟩
  have h₂ (j) := (M j).exact_sum (hb j s hs)
  have hc := integrable_finsetSum Finset.univ (fun i _ => (h₁ i).1)
  have hf := integrable_finsetSum Finset.univ (fun j _ => (h₂ j).1)
  rw [integral_congr_ae heq,integral_add hc hf,integral_finsetSum _ (fun i _ => (h₁ i).1),
    integral_finsetSum _ (fun i _ => (h₂ i).1)]
  simp_rw [fun i => (h₁ i).2,fun i => (h₂ i).2]
  rw [add_sub_cancel_left]
  exact hh s hs

end Seam

end Polygon.Transfer.NormalForm.Sectors
