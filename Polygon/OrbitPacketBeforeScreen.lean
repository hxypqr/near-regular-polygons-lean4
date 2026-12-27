import Polygon.OrbitPacketBeforeAction
import Polygon.OrbitPacketDirect

/-! Angular windows on small interior and wall charts of an actual ray. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent Coherent.Moving Shear.Billiard Shear.Billiard.Angular
open CutOrder ContinuousLinearMap Metric
open scoped SchwartzMap ContDiff Fin.CommRing ComplexConjugate
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff} {w : Y.SlotWord S} {i : Fin (S.degree+1)}
    {A : Finset (Fin (S.degree+1))}
    {z : space N} {K : Body} {U : Set 𝓢(Plane,ℂ)} {r b a : ℝ}

set_option maxHeartbeats 2500000 in
theorem actual_screen_decay (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    {k : ℕ} [NeZero k] (ha : A.card = k) (hs : ∀ j ∈ A, j+1 ∉ A) (i : Fin k)
    (hw : Y.Shielded Z S w (atSlot ha i))
    (hL : 0 ≤ L) {r b a : ℝ} (hr : 0 < r) (hb : 0 < b) (hab : b ≤ a) (ht : InBandPass C D b a)
    (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (m : ℕ) (q : ℝ) :
    let T := passage ha (elapsed P S) i
    ∃ E : ℝ, 0 ≤ E ∧
      ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∀ hF : F.Ready z, ∀ x ξ : Plane, InteriorPacket K h x →
      Retained z K r (h^angleExponent m) T b a x ξ →
      let mask := (F.place z hF).gates S w
      let P₀ := (F.place z hF).passes Z hc hd K h S
      ‖((F.place z hF).barriers S w (previous (atSlot ha i)) * P₀ (atSlot ha i) *
          (angleScreen z (Y.A.edge (w (atSlot ha i))) L (h^angleExponent m)).multiplier *
          (CutOrder.follow ha (back mask P₀) i).prod) ((G.dilate hh).scaled h x ξ)‖ ≤ E*h^q := by
  intro T
  obtain ⟨I,hI⟩ := itinerary_reverse_snoc ha hs i
  let j := atSlot ha i
  have hrev : Function.support G.reverse.g ⊆ Metric.ball 0 1 := by rwa [G.reverse_support]
  let g := G.reverse.asSchwartz (G.reverse_smooth hf) hrev
  have hV : Bornology.IsVonNBounded ℂ ({g} : Set 𝓢(Plane,ℂ)) :=
    Bornology.isVonNBounded_singleton g
  have he : courseTime P S (I++[j+1]) = T := by
    unfold j
    rw [←hI,←show courseTime P S (itinerary ha i) = T from itinerary_time ha i,
      courseTime,courseTime,List.map_reverse,List.sum_reverse]
  obtain ⟨s,hs',hscr⟩ := hw.screen_actions h₅ F hz hc hd hb hab ht X hL m q
  let ρ := min r s
  have hρ : 0 < ρ := lt_min hr hs'
  have hu' : ∀ᶠ h in 𝓝[>] (0:ℝ), h ≤ 1 :=
    eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds zero_lt_one)
  obtain ⟨U,M,hU,hM,d,hd',hm⟩ :=
    before_family_ray F.G hz hc hd I (j+1) (half_pos hρ) (half_pos hb) (2*a) hV m q
  rw [he] at hm
  obtain ⟨E,hE,hend⟩ := hscr ρ hρ (min_le_right _ _) U hU M hM
  have hN : ∀ᶠ z in 𝓝 (0:space N), z ∈ Metric.closedBall (0:space N) d :=
    Metric.closedBall_mem_nhds _ hd'
  refine ⟨E,hE,?_⟩
  filter_upwards [hm,hend,hu',along_arc X (near_tables h₅ hR),along_arc X hN] with h he₀ he₁ huh hk hd₀
    hh τ hτ z K hF x ξ hx hret mask P₀
  have hK : Arena z K := (hk τ hτ).toArena
  obtain ⟨h₁,h₂,htr⟩ := hret
  have htr' := thin_transport (hk τ hτ) (window_width ⟨hh,huh⟩ m) (half_pos hρ)
    (show ρ/2 ≤ r/2 by linarith [show ρ ≤ r from min_le_left ..]) htr
  obtain ⟨c,w',p,v,y,e,j',l,hL,hw',hj,hl,hu,hg'⟩ := Coherent.Moving.retained hK htr'
  obtain ⟨β,hβ,f,hf',hclose⟩ := he₀ hh g rfl x ξ ⟨h₁.le,h₂⟩ K z (hd₀ τ hτ) hK
    c w' p v y e j' l hL hw' hj hl hu (fun a => w (previous a))
  rw [packet_scaled g hh x ξ G (fun _ => rfl),G.view_scaled hg hh hK hx hL
    (by positivity) hj] at hclose
  let u := (G.dilate hh).scaled h x ξ
  let out := P₀ (j+1) (Y.course F.G Z hc hd K z h S (fun a => w (previous a)) I u)
  have hpass : PassageOutput z K hh U ρ (h^angleExponent m) T (M*h^q) x ξ out :=
    ⟨c,w',p,v,y,e,l,hL,hw',hl,hg',β,hβ,f,hf',hclose⟩
  have hlast := he₁ hh τ hτ hF T x ξ out h₁ h₂ hpass
  have hident : (CutOrder.follow ha (back mask P₀) i).prod u = (mask j).multiplier out := by
    change (CutOrder.follow ha (back (fun a => F.G.m z (w a))
      (Y.passes Z hc hd K h S)) i).prod u = _
    rw [← course_back F.G Z hc hd K z h w ha i,hI,course_last,previous_next]
    rfl
  change ‖((F.place z hF).barriers S w (previous j) * P₀ j)
    ((angleScreen z (Y.A.edge (w j)) L (h^angleExponent m)).multiplier
      ((CutOrder.follow ha (back mask P₀) i).prod u))‖ ≤ _
  rw [hident]
  exact hlast


theorem backTest (h₅ : 5 ≤ N) (F : Mobile Y Z) (X : space N)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, j+1 ∉ A)
    (hw : ∀ j ∈ A, Y.Shielded Z S w j) (hL : 0 ≤ L)
    (hb : 0 < b) (hab : b ≤ a) (ht : InBandPass C D b a) (q : ℝ) :
    BackTest F S w ha hc hd X b a q := by
  intro r hr i G hf hg
  exact actual_screen_decay h₅ F X hz hc hd ha hs i (hw _ (CutOrder.marked ha i))
    hL hr hb hab ht G hf hg (m+3) q

end Polygon.Transfer.NormalForm.Sectors.Mesh
