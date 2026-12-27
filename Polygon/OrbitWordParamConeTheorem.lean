import Polygon.OrbitWordParamConeRoutes
import Polygon.OrbitWordParamConeWindowData

/-! # From actual marked sector traces to arbitrary-order diffraction windows -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}


namespace Sectors

variable {n k d r : ℕ} [NeZero n] [NeZero r] {R : Body} {C : Cutoff}
    {hn : 3 ≤ n} {hR : Regular n R} {hc : Away C} {x : space n}
    {B : CircuitFamily n (m+1) k} {S : Setup hn hR hc B}

structure Local (S : Setup hn hR hc B) (x : space n) where
  F : Fin k → LocalDensity
  plan : ∀ i, Cone.Plan (B.circuits i) C x
  windows : ∀ i, Cone.SiteWindows (plan i) B.L (F i)
  error : Rate (target (m+1)) (fun h s => S.trace x h s -
    ∑ i, average B.L (F i h s))

/-- An optional entrance handling separately each finite class of ordered
mask sequences. There is no estimate for the full trace among these data. -/
theorem classified (c : S.Assignment d)
    (hi : ∀ i, ∃ F, (∃ P : Cone.Plan (B.circuits i) C x, Cone.SiteWindows P B.L F) ∧
      Remainder (m+1) hn hR (adjusted B hc) x
        (fun h s => S.block x c (.inl i) h s - average B.L (F h s)))
    (hj : ∀ j, Remainder (m+1) hn hR (adjusted B hc) x (S.block x c (.inr j))) :
    Nonempty (Local S x) := by
  choose F hF he using hi
  choose P hP using hF
  refine ⟨F,P,hP,?_⟩
  let G := fun (i : Fin k) h s => S.block x c (.inl i) h s - average B.L (F i h s)
  let V := fun j => S.block x c (.inr j)
  have hg := Rate.sum univ G (fun i _ => (he i).rate)
  have hv := Rate.sum univ V (fun j _ => (hj j).rate)
  obtain ⟨M,hM⟩ := hg.add hv
  refine ⟨M,?_⟩
  filter_upwards [hM,self_mem_nhdsWithin] with h ha hh s hs
  rw [S.split x c hh,add_sub_right_comm]
  simpa only [G,V,sum_sub_distrib] using ha s hs

def Local.jets (Y : Local S x) : JetTrace hn hR B C x where
  localTrace := Y.F
  strict i := ((Y.windows i).moving (B.common i)).jet
  split := by
    have hd := (S.compare x (target (m+1))).rate.add Y.error
    simpa only [sub_add_sub_cancel,target,Nat.cast_succ] using hd

def SectorWindows (hn : 3 ≤ n) (hR : Regular n R) (hc : Away C)
    {r : ℕ} [NeZero r] (B : CircuitFamily n r k) : Prop := by
  cases r with
  | zero => exact False
  | succ m => exact ∃ S : Setup hn hR hc B, ∀ x, Nonempty (Local S x)

variable {F : CircuitFamily n r k}

theorem SectorWindows.jets (H : SectorWindows hn hR hc F) : JetWindows hn hR C F := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ m =>
    change ∃ S : Setup hn hR hc F, ∀ x, Nonempty (Local S x) at H
    obtain ⟨S,hS⟩ := H
    exact fun x => (hS x).map Local.jets

theorem SectorWindows.approximation (H : SectorWindows hn hR hc F) :
    F.Approximation C hn hR :=
  H.jets.approximation hc

theorem SectorWindows.word (H : SectorWindows hn hR hc F) (j : ℕ) :
    WordProof hn hR j (Wave.moment F.W F.first j) :=
  H.jets.word hc j

end Sectors

end Polygon.Transfer.NormalForm
