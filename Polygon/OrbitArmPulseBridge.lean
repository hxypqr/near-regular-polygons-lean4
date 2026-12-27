import Polygon.OrbitWordParamConePulseAssembly

/-! # Transferring the retarded comparison to the finite heat criterion -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark
variable {n k d r m : ℕ} [NeZero n] [NeZero r] {R : Body} {C : Cutoff}
    {hn : 3 ≤ n} {hR : Regular n R} {hc : Away C} {x : space n}
    {B : CircuitFamily n (m+1) k} {S : Setup hn hR hc B}

theorem PulseModels.bessel {c : S.Assignment d} (H : PulseModels S x c) :
    BesselModels S x c := by
  have hr := H.regions
  constructor
  · intro i
    obtain ⟨F,hF,h⟩ := hr.critical i
    refine ⟨F,hF,h.replace ?_⟩
    filter_upwards [S.block_formula x c] with t ht s hs
    rw [← ht s hs]
  · intro j
    apply (hr.discarded j).replace
    filter_upwards [S.block_formula x c] with t ht s hs using (ht s hs _).symm

theorem PulseWindows.bessel {F : CircuitFamily n r k} (H : PulseWindows hn hR hc F) :
    BesselWindows hn hR hc F := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∃ S : Setup hn hR hc F, ∀ x, ∃ d, ∃ c : S.Assignment d, PulseModels S x c at H
    obtain ⟨S,hS⟩ := H
    change ∃ S : Setup hn hR hc F, ∀ x, ∃ d, ∃ c : S.Assignment d, BesselModels S x c
    refine ⟨S,fun x => ?_⟩
    obtain ⟨d,c,hc⟩ := hS x
    exact ⟨d,c,hc.bessel⟩

end Polygon.Transfer.NormalForm.Sectors
