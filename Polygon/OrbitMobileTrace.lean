import Polygon.OrbitRouteMovingMesh
import Polygon.OrbitHexWaveSommerfeldMaskTest
import Polygon.OrbitSpatialSlotFactors

/-! # Moving even masks with fixed spatial and temporal indices

The word alphabet and all scalar weights come from the original mesh.
Only the functions used as multipliers vary along the deformation. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h r : ℝ}
variable (F : Mobile Y Z)

/-- Insert a fixed scalar weight at every moving gate. -/
def weighted (z : space N) (a : Fin Y.A.count → ℂ) : Operators Ambient :=
  ∑ j, a j • (F.G.m z j).multiplier

/-- The product of genuine short-window propagators and moving masks.
Neither the list of labels nor its length depends on the deformation. -/
def product (z : space N) (hc : Away C) (hd : Away D) (h : ℝ)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  (List.ofFn (CutOrder.front (fun i => F.G.m z (w i))
    (Y.passes Z hc hd (body hn hR z) h S))).prod

theorem product_eq (hz : F.Ready z) (G : Tail.Fan.NormalData (body hn hR z) z)
    (hc : Away C) (hd : Away D) (hh : 0 < h)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    F.product z hc hd h S w =
      chain ((F.place z hz).slotOp z Z C D h) ((F.place z hz).slotOp z Z C D h)
        S.degree (labeled S.label w) := by
  rw [Mesh.chain_ofFn,product]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  unfold CutOrder.front Mesh.passes
  rw [TimeSlot.wave_eq]
  exact (hz.valid.window G ((F.place z hz).slot_confined hz.double (S.label i)).short
    ((S.label i).bandpass_away hc hd) hh _ _).symm

theorem product_trace (b : HilbertBasis ι ℂ Ambient)
    (hz : F.Ready z) (G : Tail.Fan.NormalData (body hn hR z) z)
    (hc : Away C) (hd : Away D) (hh : 0 < h)
    (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :
    spatialTrace b (F.product z hc hd h S w) =
      let J := (F.place z hz).slotKernel (body hn hR z) z Z C D h
      loop J J S.degree (labeled S.label w) := by
  rw [F.product_eq hz G hc hd hh]
  have H := (F.place z hz).slot_kernels hz.valid G hz.double hc hd hh
  exact H.trace H b (S.enough (by linarith [P.steps])) _

theorem slot_sum (hz : F.Ready z) (G : Tail.Fan.NormalData (body hn hR z) z)
    (hc : Away C) (hd : Away D) (hh : 0 < h)
    (a : Fin Y.A.count → ℂ) (i : TimeSlot) :
    (∑ j, a j • (F.place z hz).slotOp z Z C D h (i,j)) =
      doubleSteps Y.W Z hc hd P.t i (body hn hR z) h * F.weighted z a := by
  rw [TimeSlot.wave_eq,weighted,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_smul_comm]
  exact congrArg (a j • ·) (hz.valid.window G
    ((F.place z hz).slot_confined hz.double i).short (i.bandpass_away hc hd) hh _ _)

/-- Exact trace identity for an arbitrary schedule. The weights may be
all ones, or may encode a fixed choice of exterior cells on the coarse mesh. -/
theorem slot_trace (b : HilbertBasis ι ℂ Ambient)
    (hz : F.Ready z) (G : Tail.Fan.NormalData (body hn hR z) z)
    (hc : Away C) (hd : Away D) (hh : 0 < h)
    (a : Fin Y.A.count → ℂ) (S : Window.Schedule (P.n+1)) :
    spatialTrace b (propagate (doubleSteps Y.W Z hc hd P.t) (F.weighted z a)
      S.cuts (body hn hR z) h) =
      ∑ w : Y.SlotWord S, (∏ i, a (w i)) * spatialTrace b (F.product z hc hd h S w) := by
  have H := (F.place z hz).slot_kernels hz.valid G hz.double hc hd hh
  have he := labeled_trace H b a (S.enough (by linarith [P.steps])) S.label
  rw [S.propagate_eq]
  simp_rw [← F.slot_sum hz G hc hd hh a]
  refine he.trans (Finset.sum_congr rfl fun w _ => ?_)
  rw [F.product_trace b hz G hc hd hh]

/-- The unweighted expansion is exactly the short-window trace without
any spatial multipliers. -/
theorem slot_full (b : HilbertBasis ι ℂ Ambient)
    (hz : F.Ready z) (G : Tail.Fan.NormalData (body hn hR z) z)
    (hc : Away C) (hd : Away D) (hh : 0 < h)
    (S : Window.Schedule (P.n+1)) :
    spatialTrace b (propagate (doubleSteps Y.W Z hc hd P.t) 1
      S.cuts (body hn hR z) h) =
      ∑ w : Y.SlotWord S, spatialTrace b (F.product z hc hd h S w) := by
  have hsum (i : TimeSlot) :
      doubleSteps Y.W Z hc hd P.t i (body hn hR z) h * F.weighted z (fun _ => 1) =
      doubleSteps Y.W Z hc hd P.t i (body hn hR z) h * 1 := by
    rw [TimeSlot.wave_eq,weighted,Finset.mul_sum,mul_one]
    simp only [one_smul]
    exact (Charts.padded_resolve (F.G.m z) hz.valid.2.1 _).symm
  have he := F.slot_trace b hz G hc hd hh (fun _ => 1) S
  rw [S.propagate_eq] at he ⊢
  simpa only [Finset.prod_const_one,one_mul,hsum] using he

/-- Fixed coarse weights with moving spatial functions, before deleting
any word. -/
def expanded (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    ∑ w : Y.SlotWord (T E), Y.slotWeight r (S:=T E) w *
      spatialTrace b (F.product (h • s • x) hc hd h (T E) w)

def merged (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space N) (h s : ℝ) :=
  ∑ S ∈ isolatedSets P.n, ∑ E ∈ S.powerset, (-1:ℂ)^(S \ E).card *
    spatialTrace b (propagate (doubleSteps Y.W Z hc hd P.t)
      (F.weighted (h • s • x) (Y.farMask r)) (T E).cuts (domain hn hR x h s) h)

theorem merged_expansion (b : HilbertBasis ι ℂ Ambient) (r : ℝ)
    (T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
    (hc : Away C) (hd : Away D) (x : space N) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      F.merged b r T hc hd x h s = F.expanded b r T hc hd x h s := by
  filter_upwards [along_arc x F.ready,along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h hv ho hh s hs
  refine Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun E _ => ?_
  exact congrArg ((-1:ℂ)^(S \ E).card * ·)
    (F.slot_trace b (hv s hs) (ho s hs) hc hd hh (Y.farMask r) (T E))

end Polygon.Transfer.NormalForm.Sectors.Mobile
