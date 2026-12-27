import Polygon.OrbitPacketFinish

/-! # Uniform rapid decay of gated passage endpoints

The coefficient in the terminal phase bound is read directly from
the incoming momentum annulus. The propagation error is paid in L²
at the very end, avoiding an extra loss in its order. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open Coherent Coherent.Moving CutOrder Wall Shear.Billiard Shear.Billiard.Angular
open ContinuousLinearMap Evolution Transfer.Ray
open scoped SchwartzMap ComplexConjugate
variable {b a : ℝ} {U : Set 𝓢(Plane,ℂ)}

set_option maxHeartbeats 2200000 in
theorem Shielded.passage_actions (H : Y.Shielded Z S w i) (h₅ : 5 ≤ N)
    (F : Mobile Y Z) (hz : Confined Y.A P.radius (P.t+P.t) Z)
    (hc : Away C) (hd : Away D) (hb : 0 < b) (ha : b ≤ a) (ht : InBandPass C D b a)
    (X : space N) (m : ℕ) (q : ℝ) {ρ M : ℝ} (hρ : 0 < ρ) (hM : 0 ≤ M)
    (hs : Bornology.IsVonNBounded ℂ U) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ τ ∈ Icc (0:ℝ) 1,
      let z := h • τ • X
      let K := body hn hR z
      ∀ hF : F.Ready z,
      let Y' := F.place z hF
      let P₀ := Y'.passes Z hc hd K h S
      let W := Y'.gates S w
      ∀ (t : ℝ) (x ξ : Plane) (u : Ambient), b/2 < ‖ξ‖ → ‖ξ‖ ≤ 2*a →
      PassageOutput z K hh U ρ (h^angleExponent m) t (M*h^q) x ξ u →
      ‖(Y'.barriers S w (previous i) * CutOrder.front W P₀ i) u‖ ≤ E*h^q ∧
      ‖adjoint ((W (previous i)).multiplier * CutOrder.front W P₀ i) (mirrorWave u)‖ ≤ E*h^q := by
  let δ := min (ρ/2) 1 / 64
  have hδ : 0 < δ := by unfold δ; positivity
  let c₀ := b/(64*(1+2*a))
  have hD := hb.trans_le ha
  have hc₀ : 0 < c₀ := by unfold c₀; positivity
  obtain ⟨T,α,hT,hα,V,hV,he⟩ := H.physical_pair hz F.G hs hb hc₀ m a (q+1)
  obtain ⟨B,hB,hact⟩ := terminal_action (S:=S) (w:=w) (i:=i) F hc hd
  obtain ⟨R,hR',hcap⟩ := Y.steps_cap Z hc hd
  have hu : ∀ᶠ h in 𝓝[>] (0:ℝ), δ*h^angleExponent m < min α (F.G.radius/4) := by
    filter_upwards [narrow_chart m δ hα, narrow_chart m (2*δ) F.G.pos] with h h₁ h₂
    exact lt_min (by linarith) (by linarith [F.G.pos])
  refine ⟨R*M+B*T,by positivity,?_⟩
  filter_upwards [along_arc X he,along_arc X (near_tables h₅ hR),along_arc X Y.fine.valid,
    along_arc X (normal_data hn hR),hu,trim_scale m hδ,hV] with h hp htab hA hn' hh₁ hh₂ h₀
  intro hh τ hτ z K hF Y' P₀ W t x ξ u hlo hhi hout
  obtain ⟨c,w',p,d,y,v,l,hc',hw,hl,hg,β,hβ,g,hgin,hclose⟩ := hout
  let v₀ := fold (room K) z l (Moving.packet g hh y (‖ξ‖ • v))
  have hrad : diskChart z K y (δ*h^angleExponent m) l := by
    rwa [show δ*h^angleExponent m = min (ρ/2) 1*h^angleExponent m /64 by unfold δ; ring]
  have hgate (κ : ℝ) (hχ : ((S.label i).bandpass C D).chi 3 κ ≠ 0) :
      Y.GatePair F.G Z S w i z K h κ (elapsed P S i) v₀ (T*h^(q+1)) := by
    have hk := ht _ κ hχ
    have hκ : 0 ≤ κ := hb.le.trans hk.1
    have hsmall := lt_min_iff.mp hh₁
    refine hp τ hτ h h₀ (K:=K) (V:=room K) (hn' τ hτ) (htab τ hτ).toArena
      (hA τ hτ) rfl hh κ _ (by rwa [abs_of_nonneg hκ]) _ hh₂
      (by linarith [hsmall.2]) hsmall.1 y (‖ξ‖ • v) l hrad ?_ g hgin
    intro hn₀
    have hv : ‖v‖ = 1 := by
      have hv := congrArg norm (hc'.velocity hw.sweep)
      rw [LinearIsometryEquiv.norm_map,unit_norm (norm_pos_iff.mp ((half_pos hb).trans hlo))] at hv
      exact hv
    have hξ : ‖‖ξ‖ • v‖ = ‖ξ‖ := by rw [norm_smul,hv,mul_one,Real.norm_eq_abs,abs_norm]
    have h₁ := hg [] (by simp) y (by rw [dist_self]; positivity) (Y.A.edge (w i)+1) κ hκ
    rw [show Shear.Path.iso z [] (point (Y.A.edge (w i)+1) z) =
      point (Y.A.edge (w i)+1) z from rfl,Shear.Billiard.Angular.phase_norm hn₀] at h₁
    have h₂ : c₀*(1+‖ξ‖) ≤ ‖ξ‖/32 := by
      have h₃ := mul_le_mul_of_nonneg_left (add_le_add_right hhi 1) hc₀.le
      have h₄ : c₀*(1+2*a) = b/64 := by unfold c₀; field_simp
      linarith
    rw [hξ]
    refine le_trans ?_ h₁.le
    linarith [mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ h^angleExponent m)]
  obtain ⟨h₁,h₂⟩ := hact z hF (hn' τ hτ) h hh v₀ _ (by positivity) hgate
  have hpow : B/h*(T*h^(q+1)) = B*T*h^q := by
    simpa only [mul_one] using cost_power hh B T q 1
  rw [hpow] at h₁ h₂
  have hfront : ‖CutOrder.front W P₀ i‖ ≤ R :=
    Sectors.Angular.clip_right (W i).multiplier_bound (hcap (S.label i) K h)
  constructor
  · exact action_approx hβ hclose
      (Sectors.Angular.clip_left (Y'.A.supportMask_norm _) hfront) h₁
  refine action_approx_mirror hβ hclose ?_ h₂
  rw [adjoint.norm_map]
  exact Sectors.Angular.clip_left (W _).multiplier_bound hfront

end Polygon.Transfer.NormalForm.Sectors.Mesh
