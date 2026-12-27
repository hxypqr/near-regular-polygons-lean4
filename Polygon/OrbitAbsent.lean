import Polygon.OrbitAbsentSymbols

/-! # Local symbol criterion for the measured hexagon wave trace

The subdivision, moving partition, nested bands and registered physical
orbits are constructed before the comparison. Only local integrals on
the designated words and their reference values remain to be supplied. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical
set_option maxHeartbeats 500000
section
variable {n m k : ℕ} [NeZero n] [NeZero m] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {B : CircuitFamily n m k} {P : Subdivision hn hR B.L} {Y : Mesh P} {Z : Slab}
    {C D : Cutoff} {ℓ : ℝ} {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}

theorem Mobile.from_symbols (B : CircuitFamily n m k)
    {P : Subdivision hn hR B.L} {Y : Mesh P} (F : Mobile Y Z)
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    (H : ∀ E, Isolated E → Synced E (T E))
    (A : Mobile.Origins B Y ℓ) (hc : Away C) (hd : Surrounds D (adjusted B hc))
    (hobs : ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) (x : space n),
      Rate ((m:ℝ)/2-3/4) (fun h s => B.unscaled C hn hR h (s • x) -
          F.trimmed b ℓ T (adjusted_away B hc) hd.away x m h s))
    (h : ∀ x : space n, ∃ (ι : Type) (b : HilbertBasis ι ℂ Ambient) (U : ∀ c : Y.Center, c.Box),
       (∀ c : Y.Center, c.Valid (U c) x) ∧ F.Symbols H A b hc hd x U) :
    B.Approximation C hn hR := by
  intro x
  obtain ⟨ι,b,U,hv,hw⟩ := h x
  have hloc := F.symbol_sum H A b hc hd hw hv
  simpa only [Rate,sub_add_sub_cancel] using
    ((hobs b x).add hloc).add (B.frozen_error C hn x)

/-- A single mobile mesh and band pair at the requested resolution.
No estimate on a trace or local symbol is part of these data. -/
structure Tuned (B : CircuitFamily n m k) (P : Subdivision hn hR B.L) (ℓ η : ℝ) where
  five : 5 ≤ n
  Y : Mesh P
  Z : Slab
  F : Mobile Y Z
  scale : 4 * Y.ε ≤ ℓ
  clear : Y.ClearMesh ℓ
  short : Y.ShortPair Z η
  supported : Z.Supported
  confined : Confined Y.A P.radius (P.t+P.t) Z
  C : Cutoff
  D : Cutoff
  hc : Away C
  hd : Surrounds D (adjusted B hc)
  band : ∀ a : TimeSlot, ∀ u : ℝ, (a.bandpass (adjusted B hc) D).band.weight u ≠ 0 →
    dist u 1 < η

namespace Tuned
variable {η : ℝ} (G : Tuned B P ℓ η)

def clock := (G.F.observed_trimmed B G.five G.clear).choose

def ordered (E : Finset (Fin (P.n+1))) (h : Isolated E) : Synced E (G.clock E) :=
  ((G.F.observed_trimmed B G.five G.clear).choose_spec.1 E h).some

theorem approximation (H : ∀ E, Isolated E → Synced E (G.clock E))
    (A : Mobile.Origins B G.Y ℓ)
    (h : ∀ x : space n, ∃ (ι : Type) (b : HilbertBasis ι ℂ Ambient)
       (U : ∀ c : G.Y.Center, c.Box), (∀ c : G.Y.Center, c.Valid (U c) x) ∧
        G.F.Symbols H A b G.hc G.hd x U) : B.Approximation G.C hn hR :=
  Mobile.from_symbols B G.F H A G.hc G.hd
    (fun b => (G.F.observed_trimmed B G.five G.clear).choose_spec.2 b G.hc G.hd) h
end Tuned

/-- Time is fixed first. For all sufficiently small corner radii one can
subsequently prescribe any positive spatial and frequency tolerance. -/
theorem tuned_meshes (h₅ : 5 ≤ n) (hn : 3 ≤ n) (hR : Regular n R)
    (B : CircuitFamily n m k) {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR B.L, P.t + P.t < δ ∧
      ∀ᶠ ℓ in 𝓝[>] (0:ℝ), 0 < ℓ ∧ ∀ η : ℝ, 0 < η → Nonempty (Tuned B P ℓ η) := by
  obtain ⟨P,hp,r,hr,hy⟩ := mobile_double_meshes h₅ hn hR B.pos hδ
  refine ⟨P,hp,?_⟩
  filter_upwards [self_mem_nhdsWithin,(eventually_lt_nhds hr).filter_mono
      nhdsWithin_le_nhds] with ℓ (hℓ : 0 < ℓ) hℓr
  refine ⟨hℓ,fun η hη => ?_⟩
  obtain ⟨Y,Z,_,hs,hc,hz,hconf,⟨F⟩⟩ := hy _ (lt_min hη (show 0 < ℓ/4 by positivity))
  obtain ⟨C,D,hC,hD,hband⟩ := thin_band B hη
  obtain ⟨hy',h₁,h₂,h₃,h₄⟩ := hs
  have hl := min_le_left η (ℓ/4)
  have hl' := min_le_right η (ℓ/4)
  exact ⟨⟨h₅,Y,Z,F,by linarith,hc.shrink hℓr.le,
    ⟨hy'.trans_le hl,by linarith,by linarith,by linarith,by linarith⟩,
    hz,hconf,C,D,hC,hD,hband⟩⟩
end

variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {ℓ η : ℝ}


def HexOptions (P : Subdivision hn hR (baseLength (trials j))) (ℓ η : ℝ) : Prop :=
  ∃ (G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η)
    (A : HexSamples P ℓ G.clock), A.FineClock

def HexMatch (ht : P.t < 1) (G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η)
    (A : HexSamples P ℓ G.clock) : Prop :=
  ∀ x : space 6, ∃ (ι : Type) (b : HilbertBasis ι ℂ Ambient) (U : ∀ c : G.Y.Center, c.Box),
    (∀ c : G.Y.Center, c.Valid (U c) x) ∧ A.CoreSymbols ht G.F b G.hc G.hd x U

theorem HexMatch.approximation (ht : P.t < 1)
    {G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η}
    {A : HexSamples P ℓ G.clock} (ha : A.FineClock) (h : HexMatch ht G A) :
    (Hexagon.Physical.family (trials_pos j)).Approximation G.C hn hR := by
  apply G.approximation A.ordered (A.origins G.Y ht)
  intro x
  obtain ⟨ι,b,U,hv,hw⟩ := h x
  exact ⟨ι,b,U,hv,hw.symbols ha hv⟩

theorem hexagon_core_trace (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR (baseLength (trials j)), P.t + P.t < δ ∧ P.t < 1 ∧
      ∀ᶠ ℓ in 𝓝[>] (0:ℝ), 0 < ℓ ∧ ∀ η : ℝ, 0 < η → HexOptions P ℓ η := by
  obtain ⟨d,hd,ha⟩ := HexSamples.fine_clock (hn:=hn) hR j
  obtain ⟨P,hp,hgates⟩ := tuned_meshes (by decide) hn hR
    (Hexagon.Physical.family (trials_pos j)) (lt_min (lt_min hδ hd) zero_lt_one)
  have ht : P.t < 1 := by linarith [(lt_min_iff.mp hp).2,P.pos]
  obtain ⟨g,hg⟩ := HexCurve.family_curves hR j
  have hclear := eventually_all.mpr fun i => (HexCurve.sampled P (hg i).chain ht).2.2
  obtain ⟨hδ',hd'⟩ := lt_min_iff.mp (lt_min_iff.mp hp).1
  refine ⟨P,hδ',ht,?_⟩
  filter_upwards [hgates,hclear.filter_mono nhdsWithin_le_nhds] with ℓ hℓ hg'
  refine ⟨hℓ.1,fun η hη => ?_⟩
  obtain ⟨G⟩ := hℓ.2 η hη
  let A : HexSamples P ℓ G.clock := ⟨g,hg,hg',G.ordered⟩
  exact ⟨G,A,ha hd' A⟩

/-- At each admissible pair of time and corner scales one may choose
the tolerance and a single trial. Only that trial needs local symbols. -/
def HexCoreSymbols (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ δ : ℝ, 0 < δ ∧
    ∀ P : Subdivision hn hR (baseLength (trials j)), P.t + P.t < δ → ∀ ht : P.t < 1,
      ∀ᶠ ℓ in 𝓝[>] (0:ℝ), 0 < ℓ → (∀ η : ℝ, 0 < η → HexOptions P ℓ η) →
        ∃ η : ℝ, 0 < η ∧ ∃ (G : Tuned (Hexagon.Physical.family (trials_pos j)) P ℓ η)
          (A : HexSamples P ℓ G.clock), A.FineClock ∧ HexMatch ht G A

theorem HexCoreSymbols.approximation (H : HexCoreSymbols hn hR) (j : Fin 12) :
    ∃ (C : Cutoff) (_ : Away C),
      (Hexagon.Physical.family (trials_pos j)).Approximation C hn hR := by
  obtain ⟨δ,hδ,h⟩ := H j
  obtain ⟨P,hp,ht,hq⟩ := hexagon_core_trace hn hR j hδ
  obtain ⟨ℓ,⟨hℓ,hℓ'⟩,hm⟩ := (hq.and (h P hp ht)).exists
  obtain ⟨η,_,G,A,ha,hQ⟩ := hm hℓ hℓ'
  exact ⟨G.C,G.hc,hQ.approximation ht ha⟩

end Polygon.Transfer.NormalForm.Sectors
