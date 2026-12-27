import Polygon.OrbitActualTrace

/-! Simultaneous signed expansion of direct legs for the moving trace.
The remaining slots have the exact physical kernel, even at nonsmooth angular pairs. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mobile
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Mesh
open scoped Classical ContDiff
variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab} {C D : Cutoff}
    {ι : Type} {z : space N} {h ρ d : ℝ} {K : Body}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {l : Fin (S.degree+1) → Beam.Image}
    {J : Finset (Fin (S.degree+1))}
variable (F : Mobile Y Z)

lemma active_support (hz : F.Ready z) {v : CycleSpace S.degree}
    (hv : F.amplitude C D S w K z v ≠ 0) (i : Fin (S.degree+1)) :
    v.1 i ∈ interior K.pts ∧ v.1 i ∈ Y.A.supports (w i) ∧
      ((S.label i).bandpass C D).band.weight (v.2 i) ≠ 0 := by
  obtain ⟨hi,ha,hb⟩ := (F.place z hz).slot_support (C:=C) (D:=D) (S:=S) (w:=w)
    (K:=K) (p:=z) (z:=v) hv i
  exact ⟨hi,hz.support _ ha,hb⟩

def pulseDensity (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (K : Body) (z : space N) (h : ℝ) (A : Pulse S) (v : CycleSpace S.degree) :=
  F.amplitude C D S w K z v * ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1) *
    ∏ i, A i (v.1 (previous i)) (v.1 i) (v.2 i)

def signedValue (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1)))
    (l : Fin (S.degree+1) → Beam.Image) (x : space N) (h s : ℝ) :=
  ∫ v, F.pulseDensity C D S w (domain hn hR x h s) (h • s • x) h
    (Y.partialPath Z S (beams (Y.A.edge ∘ w) (elapsed P S) X) J (h • s • x) h l) v

lemma mixed_integrable (C D : Cutoff) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    (X : Fin (S.degree+1) → Plane) (J : Finset (Fin (S.degree+1))) (hz : F.Ready z)
    (G : Tail.Fan.NormalData K z) (h : ℝ) (l : Fin (S.degree+1) → Beam.Image) :
    Integrable (F.pulseDensity C D S w K z h
      (Y.partialPath Z S (beams (Y.A.edge ∘ w) (elapsed P S) X) J z h l)) :=
  (F.place z hz).partial_integrable Z S w (beams (Y.A.edge ∘ w) (elapsed P S) X) J C D G h l

set_option maxHeartbeats 1600000 in
theorem signed_expansion (b : HilbertBasis ι ℂ Ambient)
    (hc : Away C) (H : Surrounds D C) (hx : Y.Centered S w X d)
    (hp : Beam.MixedPrepared (beams (Y.A.edge ∘ w) (elapsed P S) X) J ρ d)
    (hw : Beam.Narrow (beams (Y.A.edge ∘ w) (elapsed P S) X) ρ (Y.slotApertures Z S))
    (x : space N) (q : ℝ) :
    Rate q (fun h s => spatialTrace b (F.product (h • s • x) hc H.away h S w) -
      ∑ l ∈ Y.mixedLabels S w X J, F.signedValue C D S w X J l x h s) := by
  obtain ⟨k,hk⟩ := exists_nat_gt q
  apply Rate.lower _ hk.le
  obtain ⟨a,c,ha,hc',hab⟩ := bandpass_interval H
  obtain ⟨B,hB,hb⟩ := hp _ hw a c ha (ha.le.trans hc') (k+(S.degree+1))
  obtain ⟨M,hM,hm⟩ := F.amplitude_cost C D S w
  let A := beams (Y.A.edge ∘ w) (elapsed P S) X
  refine ⟨M*B,?_⟩
  filter_upwards [along_arc x hb,along_arc x F.ready,along_arc x (normal_data hn hR),
    self_mem_nhdsWithin,(eventually_le_nhds (zero_lt_one : (0:ℝ) < 1)).filter_mono
      nhdsWithin_le_nhds] with h he hz hG (hh : 0 < h) hle s hs
  let z := h • s • x
  let K := domain hn hR x h s
  let Y' := F.place z (hz s hs)
  have G : Tail.Fan.NormalData K z := hG s hs
  obtain ⟨hi,hi'⟩ := F.product_field b hc H.away hh (hz s hs) G S w
  obtain ⟨hA,hu⟩ := hm z (hz s hs) K
  have hi₂ := F.mixed_integrable C D S w X J (hz s hs) G h
  rw [hi',Real.rpow_natCast]
  unfold signedValue
  rw [← integral_finsetSum _ (fun i _ => hi₂ i)]
  refine Beam.weighted_integral hA hu hi
    (integrable_finsetSum _ (fun i _ => hi₂ i)) hB hh k ?_
  intro v
  change ‖F.field C D S w K z h v -
    ∑ l ∈ Fintype.piFinset (Beam.labels A J), Y'.imageField C D K h S w
      (Y'.partialPath Z S A J z h l) v‖ ≤ _
  rw [Y'.mixed_sum Z S w A J,field]
  have hactual := Y.bare_actual Z S w A (fun _ => rfl) z h v
  rw [hactual]
  apply Beam.weight_bound hB hh
  intro hv
  have ht := F.active_support (hz s hs) (C:=C) (D:=D) (S:=S) (w:=w) (K:=K) (v:=v) hv
  apply he s hs G
  · intro i
    have hm' := hx.covers v.1 (fun j => (ht j).2.1) i
    exact ⟨hm'.1,(ht _).1,hm'.2,(ht _).1⟩
  · exact ⟨hh,hle⟩
  intro i
  have hh' := hab _ _ (ht i).2.2
  rwa [abs_of_pos (ha.trans_le hh'.1)]

end Polygon.Transfer.NormalForm.Sectors.Mobile
