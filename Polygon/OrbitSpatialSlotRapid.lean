import Polygon.OrbitSpatialSlotCost

/-! # One off-front step suffices for a mixed-time word -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}

namespace Mesh
variable (Y : Mesh P)

variable {S : Window.Schedule (P.n+1)} {Z : Slab}

def slotMiss (Z : Slab) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S) :=
  ∃ i U, ((S.label i).aperture Y.W Z).Rapid U ∧
    ∀ᶠ p in 𝓝 (0:space N), Y.A.separated p w i U

theorem slot_rapid (hc : Away C) (hd : Away D) (x : space N) (q : ℝ)
    (w : Y.SlotWord S) (H : Y.slotMiss Z S w) :
    Rate q (fun h s => Y.slotIntegral Z C D x h s S w) := by
  obtain ⟨i,U,hU,he⟩ := H
  obtain ⟨a,ha,hg⟩ := Y.A.safe_near hn hR
  obtain ⟨j,hj⟩ := exists_nat_gt q
  obtain ⟨M,_,hm⟩ := Y.slot_cost S Z hc hd ha
  have hw := (S.label i).bandpass_away hc hd
  obtain ⟨B,_,hb⟩ := Y.A.rapid_link (a:=a) hw hw hU w i (j+2*S.degree)
  apply Rate.lower _ hj.le
  refine ⟨B*M^S.degree*(∫ y, Y.A.mass y)^(S.degree+1),?_⟩
  filter_upwards [Cone.along_arc x he,Cone.along_arc x hg,self_mem_nhdsWithin,
    (eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono nhdsWithin_le_nhds]
    with h hu hp hh hl s hs
  change 0 < h at hh
  rw [Real.rpow_natCast]
  unfold slotIntegral
  apply loop_rapid_bound (S:=fun a : Y.Tag => Y.A.supports a.2)
    (Layout.integrable Y.fine.smooth) Y.A.nonneg (labeled S.label w) i hh j M B
  · have ht := hb (domain hn hR x h s) _ (hp s hs) (hu s hs) h
      ((S.label i).instant P.t) hh
    rw [self_step] at ht
    rw [self_step]
    exact ht
  intro l _
  rw [self_step]
  exact hm _ _ (hp s hs) h hh hl.le w l

end Mesh
end Polygon.Transfer.NormalForm.Sectors
