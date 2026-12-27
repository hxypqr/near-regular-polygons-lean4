import Polygon.OrbitSpatialEncoded

/-! # A fixed family of one- and two-step products for polygons in motion -/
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

def scheduled (r : ℝ) (S : Window.Schedule (P.n+1)) (K : Body) (h : ℝ)
    (hc : Away C) (hd : Away D) :=
  Window.interpret (padded K (Window.smooth K Y.W hd h P.t))
    (padded K (Window.smooth K Y.W hc h P.t)) (Y.exteriorMult r) S.cuts

theorem schedule_exists (E : Finset (Fin (P.n+1))) (he : Isolated E) :
    ∃ S : Window.Schedule (P.n+1), ∀ (r : ℝ) {C D : Cutoff} (hc : Away C) (hd : Away D)
      (x : space N), ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient),
        spatialTrace b (Y.cutChain r E (domain hn hR x h s) h hc hd) =
          spatialTrace b (Y.scheduled r S (domain hn hR x h s) h hc hd) := by
  obtain ⟨S,hS⟩ := cyclic_schedule (cuts_valid he) P.steps
  refine ⟨S,?_⟩
  intro r C D hc hd x
  obtain ⟨σ,hσ,hK⟩ := lower_slope hn hR x
  obtain ⟨_,_,hb⟩ := smooth_fourth Y.W hd hσ
  filter_upwards [hK,self_mem_nhdsWithin,(eventually_lt_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
    nhdsWithin_le_nhds] with h hs hh hu s hs' ι b
  rw [Y.encoded_chain]
  unfold scheduled
  apply hS
  intro i j
  let K := domain hn hR x h s
  have hm := hb _ (hs s hs') h P.t hh hu.le
  let g (i : Bool) : Operators Ambient := if i then 1 else Y.exteriorMult r
  have ha := (double_square (smooth_diagonal K Y.W hd h P.t) hm (g i)).right (g j)
  unfold Window.link
  rw [← mul_assoc]
  exact ⟨_,ha⟩

end Mesh
end Polygon.Transfer.NormalForm.Sectors
