import Polygon.OrbitWordParamConeExact
import Polygon.OrbitWordParamConeBesselAssembly

/-! # The retarded kernel route criterion at arbitrary order -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
variable {n k d r m : ℕ} [NeZero n] [NeZero r] {R : Body} {C : Cutoff}
    {hn : 3 ≤ n} {hR : Regular n R} {hc : Away C} {x : space n}

namespace Sectors
variable {B : CircuitFamily n (m+1) k} {S : Setup hn hR hc B}

/-- The critical and discarded terms are built from the finite image sum
and the physical delayed emission at each actual moving corner. -/
structure PulseModels (S : Setup hn hR hc B) (x : space n) (c : S.Assignment d) : Prop where
  critical : ∀ i, ∃ F, (∃ P : Cone.Plan (B.circuits i) C x, Cone.SiteWindows P B.L F) ∧
    Remainder (m+1) hn hR (adjusted B hc) x
      (fun h s => S.pulseBlock x c (.inl i) h s - average B.L (F h s))
  discarded : ∀ j, Remainder (m+1) hn hR (adjusted B hc) x (S.pulseBlock x c (.inr j))

theorem PulseModels.regions {c : S.Assignment d} (H : PulseModels S x c) :
    RegionModels S x c := by
  constructor
  · intro i
    obtain ⟨F,hF,h⟩ := H.critical i
    refine ⟨F,hF,h.replace ?_⟩
    filter_upwards [S.pulse_formula x c] with t ht s hs
    rw [ht s hs]
  · intro j
    apply (H.discarded j).replace
    filter_upwards [S.pulse_formula x c] with t ht s hs using ht s hs _

def PulseWindows (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    {r : ℕ} [NeZero r] (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∃ S : Setup hn hR hc B, ∀ x, ∃ d, ∃ c : S.Assignment d,
      PulseModels S x c

variable {F : CircuitFamily n r k}

theorem PulseWindows.regions (H : PulseWindows hn hR hc F) : RegionWindows hn hR hc F := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∃ S : Setup hn hR hc F, ∀ x, ∃ d, ∃ c : S.Assignment d, PulseModels S x c at H
    obtain ⟨S,hS⟩ := H
    refine ⟨S,fun x => ?_⟩
    obtain ⟨d,c,hc⟩ := hS x
    exact ⟨d,c,hc.regions⟩

theorem PulseWindows.approximation (H : PulseWindows hn hR hc F) :
    F.Approximation C hn hR :=
  H.regions.approximation

theorem PulseWindows.word (H : PulseWindows hn hR hc F) (j : ℕ) :
    WordProof hn hR j (Wave.moment F.W F.first j) :=
  H.regions.word j

end Sectors
end Polygon.Transfer.NormalForm
