import Polygon.OrbitHexWindowExactClasses
import Polygon.OrbitHexWindowExactTrace
import Polygon.OrbitRouteStrictMasks

/-! # All three visits admit strict, uniformly valid diffraction symbols -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone CornerPlan

namespace CornerPlan
open Shear CutOrder
variable {k : ℕ} {K : Body} {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin 6}
    {T : Fin (k+1) → ℝ} {j : Fin 12} {C : CornerPlan e T X}

theorem hex_strict (hK : Regular 6 K) (h : C.Located K) (hv : ¬C.Varies K)
    (hc : C.cuts.card = 3) (f : Equiv.Perm (Fin 3))
    (hf : ∀ i, length hc (f i) = Hexagon.Packet.segment j i) :
    ∀ t ∈ C.cuts, Strict e X t := by
  obtain ⟨M,ha⟩ := aligned hc (by decide) hK h hv
  have he (u) : (M u).length 0 = Hexagon.Packet.segment j (f.symm u) := by
    rw [ha.time,←hf,Equiv.apply_symm_apply]
  have G := (Tail.Fan.normal_data (by decide : 3 ≤ 6) hK).self_of_nhds
  rw [regular_zero _ hK] at G
  intro t ht
  obtain ⟨i,rfl⟩ := CutOrder.enumerate hc ht
  by_contra hstr
  have hg := ha.geometric hc (by decide) G h i hstr
  have hh := geometric_product (by decide : 5 ≤ 6) hg
  rw [he,he] at hh
  exact segment_product_ne j (f.symm.injective.ne
    (show i-1 ≠ i by fin_cases i <;> decide)) hh

end CornerPlan

variable {R : Body} {r η : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {Z : Slab} {ρ σ : Accuracy P} {U : Y.Anchors}

theorem ThreeVisits.shielded (H : ThreeVisits Y r Z σ η U)
    (hp : Y.Placed r Z σ η U) (ha : RefinesMixed P r ρ σ)
    (ht : StrictTolerance P r ρ) (hs : Y.ShortPair Z η) :
    ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
      ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i := by
  rintro S w hw ⟨l,hl⟩ i hi
  obtain ⟨hh,hd,hv,_,hc,⟨f,hf,_⟩,_⟩ := H S w hw l hl
  exact hp.shielded ha ht hs hw hh ((mem_strictCuts i).mpr
    ⟨hi,hex_strict hR hd hv hc f hf i hi⟩)

end Polygon.Transfer.NormalForm.Sectors

