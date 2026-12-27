import Polygon.OrbitWordParamConeFiniteTrace
import Polygon.OrbitWordParamConeRegionAssembly

/-! # The finite-heat route criterion at arbitrary order -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
variable {n k d r m : ℕ} [NeZero n] [NeZero r] {R : Body} {C : Cutoff}
    {hn : 3 ≤ n} {hR : Regular n R} {hc : Away C} {x : space n}

omit [NeZero r] in
lemma Remainder.replace {f g : ℝ → ℝ → ℂ}
    (H : Remainder r hn hR C x f)
    (h : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Icc (0:ℝ) 1, g t s = f t s) :
    Remainder r hn hR C x g := by
  have he : Remainder r hn hR C x (fun t s => g t s - f t s) := by
    apply Remainder.zero
    filter_upwards [h] with t ht s hs using sub_eq_zero.mpr (ht s hs)
  simpa only [sub_add_cancel] using he.add H

namespace Sectors
variable {B : CircuitFamily n (m+1) k} {S : Setup hn hR hc B}

/-- The invariant sector waves in the comparison input have been replaced
by simultaneous strong reconstruction from the angular Bessel expansion. -/
structure BesselModels (S : Setup hn hR hc B) (x : space n) (c : S.Assignment d) : Prop where
  critical : ∀ i, ∃ F, (∃ P : Cone.Plan (B.circuits i) C x, Cone.SiteWindows P B.L F) ∧
    Remainder (m+1) hn hR (adjusted B hc) x
      (fun h s => S.reconstructed x c (.inl i) h s - average B.L (F h s))
  discarded : ∀ j, Remainder (m+1) hn hR (adjusted B hc) x (S.reconstructed x c (.inr j))

theorem BesselModels.regions {c : S.Assignment d} (H : BesselModels S x c) :
    RegionModels S x c := by
  constructor
  · intro i
    obtain ⟨F,hF,h⟩ := H.critical i
    refine ⟨F,hF,h.replace ?_⟩
    filter_upwards [S.block_formula x c] with t ht s hs
    rw [ht s hs]
  · intro j
    apply (H.discarded j).replace
    filter_upwards [S.block_formula x c] with t ht s hs using ht s hs _

def BesselWindows (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    {r : ℕ} [NeZero r] (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∃ S : Setup hn hR hc B, ∀ x, ∃ d, ∃ c : S.Assignment d,
      BesselModels S x c

variable {F : CircuitFamily n r k}

theorem BesselWindows.regions (H : BesselWindows hn hR hc F) : RegionWindows hn hR hc F := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∃ S : Setup hn hR hc F, ∀ x, ∃ d, ∃ c : S.Assignment d, BesselModels S x c at H
    obtain ⟨S,hS⟩ := H
    refine ⟨S,fun x => ?_⟩
    obtain ⟨d,c,hc⟩ := hS x
    exact ⟨d,c,hc.regions⟩

theorem BesselWindows.approximation (H : BesselWindows hn hR hc F) :
    F.Approximation C hn hR :=
  H.regions.approximation

theorem BesselWindows.word (H : BesselWindows hn hR hc F) (j : ℕ) :
    WordProof hn hR j (Wave.moment F.W F.first j) :=
  H.regions.word j

end Sectors
end Polygon.Transfer.NormalForm
