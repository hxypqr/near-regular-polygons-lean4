import Polygon.OrbitPacketDirect

/-! # Physical trace bound with the single backward test

The estimate applies to the true moving product of windowed
propagators, indexed by a word of the original mesh. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Annulus
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {i : Fin (S.degree+1)} {C D : Cutoff}
open scoped ContDiff
open Coherent Shear.Billiard Shear.Billiard.Angular CutOrder
variable {m : ℕ} {a b : ℝ} {A : Finset (Fin (S.degree+1))}

set_option maxHeartbeats 1800000 in
theorem back_adjacent (h₅ : 5 ≤ N) (F : Mobile Y Z) {ℓ : ℝ}
    (hw : w ∈ Y.surviving ℓ Z S)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a)
    (x : space N) (q : ℝ) (he : BackTest F S w ha hc hd x b a (q+2)) :
    ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      let z := h • s • x
      ∀ hF : F.Ready z,
      let X := (F.place z hF).restrictedOp Z C D z h S w
      let U := Y.screensAt S w ha z h
      Sectors.Angular.Adjacent (fun i => X (atSlot ha i)) (fun i => (follow ha X i).prod)
        (fun i => (U i).multiplier) (fun i => (U i).multiplier) (E*h^q) := by
  obtain ⟨G,hf,hg⟩ := small_profile (show (0:ℝ) < 1 from zero_lt_one)
  obtain ⟨r,hr,hr'⟩ := enclosed Y.fine.smooth
  obtain ⟨M,hM,hm⟩ :=
    back_pinned_reduction h₅ F hw ha hs hnn hz hc hd hb ha' ht x q he G hf hg.subset
  obtain ⟨B,hB,hb'⟩ := Y.steps_cap Z hc hd
  let T := 2*B^(P.n+1)*B^(P.n+1)
  have hT : 0 ≤ T := by unfold T; positivity
  have hp := cost_nonneg (r+1) (mul_nonneg hT hM)
  refine ⟨(2*π)⁻¹^2 * packetCost (r+1) (T*M),by positivity,?_⟩
  filter_upwards [hm,along_arc x (normal_data hn hR),self_mem_nhdsWithin,
    (eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h h₁ hn' hh hu s hs' z hF
  change 0 < h at hh
  let Y' := F.place z hF
  have hW (i) := angleScreen_spec z (Y.A.edge (w (atSlot ha i))) L
    (show 0 < h^angleExponent (m+3) by positivity)
  have hE : Enclosed Y'.A r := fun j _ hy => hr' j _ (hF.support j hy)
  have hcap : PacketCaps (Y'.gates S w) (Y'.passes Z hc hd (body hn hR z) h S) T :=
    packet_caps _ (slot_count (P:=P) S) hB (fun i => hb' (S.label i) _ h)
  exact PinnedRapidSides.adjacent hg.subset hh hu hE
    (e:=fun i => Y.A.edge (w (atSlot ha i))) hW hcap
    (restricted_front (Y:=Y') hF.valid (hn' s hs') hF.double hc hd hh w)
    (h₁ hh s hs' hF (r+1))

set_option maxHeartbeats 2200000 in
theorem back_truncation (h₅ : 5 ≤ N) (F : Mobile Y Z) {ℓ : ℝ}
    (hw : w ∈ Y.surviving ℓ Z S)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a)
    (x : space N) (he : BackTest F S w ha hc hd x b a (target (m+3)+1+2)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1,
      let z := h • s • x
      ∀ hF : F.Ready z, Sectors.Angular.Truncation (m+3) h M
        (List.ofFn ((F.place z hF).restrictedOp Z C D z h S w)) := by
  obtain ⟨E,hE,he'⟩ :=
    back_adjacent h₅ F hw ha hs hnn hz hc hd hb ha' ht x (target (m+3)+1) he
  let J := (charts N L).ncard
  choose c hc' hsch using fun i => (hs _ (CutOrder.marked ha i)).mobile_schur F hc hd J
  obtain ⟨B,hB,hb'⟩ := Y.steps_cap Z hc hd
  let M := max (B^(P.n+1)) (max E (∑ i, c i))
  have hM₁ : B^(P.n+1) ≤ M := le_max_left ..
  have hM : 1 ≤ M := (one_le_pow₀ hB).trans hM₁
  have hM₂ : E ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM₃ (i) : c i ≤ M := (Finset.single_le_sum (f:=c)
    (fun j _ => (hc' j).le) (Finset.mem_univ i)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨M^3,by positivity,?_⟩
  filter_upwards [he',along_arc x (eventually_all.mpr hsch),along_arc x (normal_data hn hR),
    self_mem_nhdsWithin,(eventually_le_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds]
    with h he₀ hc₀ hn' hh hu s hs' z hF
  change 0 < h at hh
  let Y' := F.place z hF
  let X := Y'.restrictedOp Z C D z h S w
  let U := Y.screensAt S w ha z h
  have hX (i) : ‖X i‖ ≤ B := by
    unfold X
    rw [restricted_front (Y:=Y') hF.valid (hn' s hs') hF.double hc hd hh w i]
    exact Sectors.Angular.clip_left (Y'.A.supportMask_norm _)
      (Sectors.Angular.clip_right (FilterMask.multiplier_bound _) (hb' (S.label i) _ h))
  have hc₁ (i) := hc₀ s hs' i hF h ⟨hh,hu⟩
  refine Sectors.Angular.marked ha X (fun i => (U i).multiplier) (fun i => (U i).multiplier)
    hh hM (fun i => (follow_bound ha X i hB (fun j _ => hX j)).trans
      ((pow_le_pow_right₀ hB (slot_count (P:=P) S)).trans hM₁))
    (fun i => mask_contracts _) (fun i => mask_contracts _) ?_ ?_ ?_
  · intro i
    obtain ⟨hn',hs',_⟩ := hc₁ i
    exact ⟨hn'.trans (hM₃ i),Sectors.Angular.enlarge hs'
      (div_le_div_of_nonneg_right (hM₃ i) hh.le)⟩
  · intro i
    let γ := h^angleExponent (m+3)
    have hγ : 0 < γ := by unfold γ; positivity
    have hU := (angleScreen_spec z (Y.A.edge (w (atSlot ha i))) L hγ).slices
    obtain ⟨hu₁,hu₂⟩ := (hc₁ i).2.2 γ hγ (U i) (U i) hU hU
    have hpow : c i * γ^2 / h = c i * h^(2*angleExponent (m+3)-1) := by
      unfold γ
      rw [Real.rpow_sub_one hh.ne',←Real.rpow_mul_natCast hh.le]
      norm_num
      rw [mul_comm (angleExponent (m+3)),mul_div_assoc]
    rw [hpow] at hu₂
    exact ⟨hu₁.trans (mul_le_mul_of_nonneg_right (hM₃ i) hγ.le),
      Sectors.Angular.enlarge hu₂ (mul_le_mul_of_nonneg_right (hM₃ i) (by positivity))⟩
  intro i
  have hl := mul_le_mul_of_nonneg_right hM₂ (by positivity : 0 ≤ h^(target (m+3)+1))
  exact ⟨(he₀ s hs' hF i).1.trans hl,(he₀ s hs' hF i).2.trans hl⟩

theorem back_slot_rate (h₅ : 5 ≤ N) (F : Mobile Y Z) {ℓ : ℝ}
    (hw : w ∈ Y.surviving ℓ Z S)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a)
    (x : space N) (he : BackTest F S w ha hc hd x b a (target (m+3)+1+2))
    {ι : Type} (basis : HilbertBasis ι ℂ Ambient) :
    Rate (target (m+3)) (fun h s => spatialTrace basis (F.product (h • s • x) hc hd h S w)) := by
  obtain ⟨B,hB,hb'⟩ := back_truncation h₅ F hw ha hs hnn hz hc hd hb ha' ht x he
  refine ⟨Sectors.Angular.majorant (m+3-3) B,?_⟩
  filter_upwards [hb',along_arc x F.ready,along_arc x (normal_data hn hR),
    self_mem_nhdsWithin] with h ht' hv ho hh s hs'
  have hF := hv s hs'
  let Y' := F.place (h • s • x) hF
  rw [F.product_restricted basis hF (ho s hs') hc hd hh (S:=S) w]
  refine (ht' s hs' hF).bound basis hh hB ?_
  intro T hT
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hT
  have ha' : Sectors.Angular.IntegralOp (Y'.slotOp (h • s • x) Z C D h (S.label i,w i)) :=
    ⟨_,Y'.slot_kernels hF.valid (ho s hs') hF.double hc hd hh (S.label i,w i)⟩
  exact ha'.restrict _ _

end Polygon.Transfer.NormalForm.Sectors.Mesh
