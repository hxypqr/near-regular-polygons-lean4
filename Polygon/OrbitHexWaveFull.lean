import Polygon.OrbitHexWaveLeaves
import Polygon.OrbitHexWaveBrackets

/-! The remaining hexagonal input separates the strict three-vertex
charts from angularly localized products with four strict passages.
The latter only need operator and Hilbert-Schmidt estimates. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology Transfer OrbitMark Physical

variable {j : Fin 12} {U : Routes j} {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {C : Cutoff} {x : space 6}

structure Localization (hn : 3 ≤ 6) (hR : Regular 6 R) (U : Routes j) (C : Cutoff)
    (x : space 6) where
  localTrace : Circuit 6 3 → ℝ → ℝ → ℝ → ℝ → ℂ
  strict : ∀ D ∈ U.pool, StrictWindow D C (baseLength (trials j)) x (localTrace D)
  count : ℕ
  extra : Fin count → ℝ → ℝ → ℂ
  windows : ∀ i, Strict.Angular (extra i)
  excluded : ℝ → ℝ → ℂ
  off : Rate 1 excluded
  split : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1,
    raw hn hR C (baseLength (trials j)) h (s • x) =
      (∑ D ∈ U.pool, average (baseLength (trials j)) (localTrace D h s)) +
        (∑ i, extra i h s) + excluded h s

def Localization.propagation (T : Localization hn hR U C x) : Propagation hn hR U C x where
  localTrace := T.localTrace
  strict := T.strict
  split := by
    have he := Rate.sum Finset.univ T.extra (fun i _ => (T.windows i).rate)
    obtain ⟨M,hM⟩ := he.add (T.off.lower (by norm_num))
    refine ⟨M,?_⟩
    filter_upwards [hM,T.split] with h hm hs s hs'
    rw [hs s hs',add_assoc,add_sub_cancel_left]
    exact hm s hs'

def Localizations (hn : 3 ≤ 6) (hR : Regular 6 R) : Prop :=
  ∀ j : Fin 12, ∃ (C : Cutoff) (U : Routes j), Away C ∧
    ∀ x, Nonempty (Localization hn hR U C x)

theorem Localizations.windows (H : Localizations hn hR) : Windows hn hR := by
  intro j
  obtain ⟨C,U,hc,h⟩ := H j
  exact ⟨C,U,hc,fun x => (h x).map Localization.propagation⟩

theorem Localizations.expansion (H : Localizations hn hR) : Expansion hn hR :=
  H.windows.expansion

theorem Localizations.closed (H : Localizations hn hR) : Physical.Bounds hn hR :=
  H.windows.closed

end Polygon.Hexagon.Packet
