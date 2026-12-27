import Polygon.OrbitAbsentFamilySymbols
import Polygon.OrbitAbsent
import Polygon.OrbitRouteIsolation

/-! # A physical sampling criterion for a general isolated family

Only the local oscillatory integrals and their values on the reference axes
are requested. The common time subdivision, temporal and spatial partitions,
the physical samples of every leg and all the signed sums are constructed.
The spatial tolerance can be chosen after the time and corner scales. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n m k}

variable {P : Subdivision hn hR B.L} {ℓ η : ℝ}

/-- One mobile partition and one pair of bands, with a simultaneous
recording of all actual orbits at the chosen observation times. -/
def PhysicalOptions (B : CircuitFamily n m k) (P : Subdivision hn hR B.L) (ℓ η : ℝ) : Prop :=
  ∃ (G : Tuned B P ℓ η), Nonempty (PhysicalSamples B P ℓ G.clock)

def PhysicalMatch (G : Tuned B P ℓ η) (A : PhysicalSamples B P ℓ G.clock) : Prop :=
  ∀ x : space n, ∃ (ι : Type) (b : HilbertBasis ι ℂ Ambient) (U : ∀ c : G.Y.Center, c.Box),
    (∀ c : G.Y.Center, c.Valid (U c) x) ∧ A.CoreSymbols G.F b G.hc G.hd x U

theorem PhysicalMatch.approximation {G : Tuned B P ℓ η} {A : PhysicalSamples B P ℓ G.clock}
    (h : PhysicalMatch G A) : B.Approximation G.C hn hR := by
  apply G.approximation A.ordered (A.origins G.Y)
  intro x
  obtain ⟨ι,b,U,hv,hw⟩ := h x
  exact ⟨ι,b,U,hv,hw.symbols G.five hv⟩

/-- Arbitrary circuit families. The time subdivision and the corner scale
are independent of the eventual spatial and band tolerance. -/
theorem physical_core_trace (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hR : Regular n R)
    (h : FamilyCurve.Physical R B) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR B.L, P.t + P.t < δ ∧
      ∀ᶠ ℓ in 𝓝[>] (0:ℝ), 0 < ℓ ∧ ∀ η : ℝ, 0 < η → PhysicalOptions B P ℓ η := by
  obtain ⟨σ,hσ,g,hg⟩ := FamilyCurve.family_curves hn hR h
  obtain ⟨P,hp,hgates⟩ := tuned_meshes h₅ hn hR B (lt_min hδ hσ)
  have ht : P.t < σ := by linarith [(lt_min_iff.mp hp).2,P.pos]
  have hclear := eventually_all.mpr fun i => (FamilyCurve.sampled P (hg i).chain ht).2.2
  refine ⟨P,(lt_min_iff.mp hp).1,?_⟩
  filter_upwards [hgates,hclear.filter_mono nhdsWithin_le_nhds] with ℓ hℓ hg'
  refine ⟨hℓ.1,fun η hη => ?_⟩
  obtain ⟨G⟩ := hℓ.2 η hη
  exact ⟨G,⟨⟨σ,ht,g,hg,hg',G.ordered⟩⟩⟩

/-- The local comparison is required for a single chosen mesh and pair of
bands. Their resolution may depend on both earlier choices of scale. -/
def PhysicalCoreSymbols (hn : 3 ≤ n) (hR : Regular n R) (B : CircuitFamily n m k) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ P : Subdivision hn hR B.L, P.t + P.t < δ →
    ∀ᶠ ℓ in 𝓝[>] (0:ℝ), 0 < ℓ → (∀ η : ℝ, 0 < η → PhysicalOptions B P ℓ η) →
      ∃ η : ℝ, 0 < η ∧ ∃ (G : Tuned B P ℓ η) (A : PhysicalSamples B P ℓ G.clock),
        PhysicalMatch G A

theorem PhysicalCoreSymbols.approximation (H : PhysicalCoreSymbols hn hR B)
    (h₅ : 5 ≤ n) (h : FamilyCurve.Physical R B) :
    ∃ (C : Cutoff) (_ : Away C), B.Approximation C hn hR := by
  obtain ⟨δ,hδ,H⟩ := H
  obtain ⟨P,hp,hq⟩ := physical_core_trace h₅ hn hR h hδ
  obtain ⟨ℓ,⟨hℓ,hℓ'⟩,hm⟩ := (hq.and (H P hp)).exists
  obtain ⟨η,_,G,A,hQ⟩ := hm hℓ hℓ'
  exact ⟨G.C,G.hc,hQ.approximation⟩

open Shear Shear.Axis
variable {h₅ : 5 ≤ n} {S : Shear.Selection n (canonical h₅).available (Fin m)}
    {O : Fin k → Order n m (Fin m)} {hm : 3 ≤ m} {hk : 0 < k} {hl : ∀ i, (O i).legal S.F}

theorem PhysicalCoreSymbols.isolated
    (H : PhysicalCoreSymbols hn hR (Order.family O S h₅ hm hk hl))
    (I : IsolatedWindow h₅ hR S O) :
    ∃ (C : Cutoff) (_ : Away C), (Order.family O S h₅ hm hk hl).Approximation C hn hR := by
  apply H.approximation h₅
  intro i j
  have h := I.stable.stable.self_of_nhds i j
  rw [regular_zero _ hR] at h
  exact h

end Polygon.Transfer.NormalForm.Sectors
