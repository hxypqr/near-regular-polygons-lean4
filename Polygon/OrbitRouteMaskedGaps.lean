import Polygon.OrbitRoutePassageTimes
import Polygon.OrbitRoutePacketPass
import Polygon.OrbitSpatialAngularSeparation

/-! # Simultaneous physical angular masks for all marked transitions

A single finite size bound and one set of derivative constants work
for all h and all the marks. Both directions of the same unmarked
transition use its true total time and the matching support. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Set Filter Topology OrbitMark OrbitFactor Tail Tail.Fan CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone CutOrder
open Shear.Billiard.Angular
variable {N r : ℕ} [NeZero N] [NeZero r] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {A : Finset (Fin (S.degree+1))}

def ClearGaps (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = r) (z : space N) (ρ a : ℝ) (U : Fin r → FilterMask) :=
  ∀ i, let j := atSlot ha i
       let k := atSlot ha (i+1)
       let t := passage ha (elapsed P S) i
       t ∈ Ioo 0 L ∧
        Shear.Billiard.Angular.Alternative z (body hn hR z) (Y.A.edge (w j)) ρ a t (U i) (Y.A.supports (w j)) ∧
        Shear.Billiard.Angular.Alternative z (body hn hR z) (Y.A.edge (w k)) ρ a t (U (i+1))
          (Y.A.supports (w (previous k)))

theorem masked_gaps (h₅ : 5 ≤ N) {b : ℝ} (hw : w ∈ Y.surviving b Z S)
    (ha : A.card = r) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (x : space N) (m : ℕ) :
    ∃ (ρ : ℝ) (D : ℕ → ℝ), 0 < ρ ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      let z := h • s • x
      ∃ U : Fin r → FilterMask,
        (∀ i, Y.windowsAt m (charts N L).ncard 2 S w (atSlot ha i) z h (U i) ∧
          Shear.Billiard.Angular.Screen z (Y.A.edge (w (atSlot ha i))) L (h^angleExponent m) D (U i)) ∧
        Y.ClearGaps S w ha z ρ (h^angleExponent m) U := by
  obtain ⟨ρ,hρ,hr⟩ := marked_collars hw ha hs
  obtain ⟨D,hD⟩ := screens N L
  refine ⟨ρ,D,hρ,?_⟩
  filter_upwards [along_arc x hr,along_arc x (Shear.Billiard.near_tables h₅ hR),
    self_mem_nhdsWithin,(eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h hh he hp h₁ s hss
  change 0 < h at hp
  have hm : 0 ≤ angleExponent m := by
    unfold angleExponent
    rw [sub_nonneg,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) m]
  have hl : h^angleExponent m ∈ Ioc (0:ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hp _,Real.rpow_le_one hp.le h₁ hm⟩
  choose U hU using fun i => hD (h • s • x) (Y.A.edge (w (atSlot ha i))) _ hl.1
  refine ⟨U,fun i => ⟨(hU i).slices,hU i⟩,?_⟩
  intro i
  have ht := passage_time (P:=P) ha hnn i
  have ht' : passage ha (elapsed P S) i ∈ Icc 0 L := ⟨ht.1.le,ht.2.le⟩
  exact ⟨ht,(hU i).alternative (he s hss) hρ hl ht'
    (fun p h => hh s hss i p (Or.inr h)),
    (hU (i+1)).alternative (he s hss) hρ hl ht'
      (fun p h => hh s hss (i+1) p (Or.inl h))⟩

end Polygon.Transfer.NormalForm.Sectors.Mesh
