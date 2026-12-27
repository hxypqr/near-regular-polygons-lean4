import Polygon.OrbitHexWindowExactResolved
import Polygon.OrbitHexWindowExactWordMass

/-! # Observed finite-symbol expansion with synchronized physical samples

The same mesh and the same schedule supply both the approximation of
the observed trace and the exact multiplicity of each physical curve. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
open scoped Classical ContDiff
variable {R : Body} {r L : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R}
    {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}

open Shear Shear.Billiard CornerRate Cone.Slab Cone.Slab.Slice

theorem hex_registered_model (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12)
    {δ : ℝ} (hδ : 0 < δ) :
    let M := Hexagon.Physical.family (trials_pos j)
    ∃ P : Subdivision hn hR (baseLength (trials j)), P.t + P.t < δ ∧ ∀ᶠ r in 𝓝[>] (0:ℝ),
      ∀ ρ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ ε : ℝ, 0 < ε → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (σ : Accuracy P) (U : Y.Anchors) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
          (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) ∧
          0 < η ∧ η < ε ∧ 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧
          Confined Y.A P.radius (P.t+P.t) Z ∧ Mesh.InBand (adjusted M hc) D η ∧
          RefinesMixed P r ρ σ ∧ Y.Placed r Z σ η U ∧ ThreeVisits Y r Z σ η U ∧
          HexModels Y r Z σ η U ∧ Nonempty (HexSamples P r F) ∧
          (∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, Y.ActiveSlot U S w →
            ∀ i ∈ Y.anchorCuts U S w, Y.Shielded Z S w i) ∧
          ∀ (x : space 6) (k : ℕ) (q : ℝ), q ≤ k → Rate q (fun h s =>
            M.unscaled C hn hR h (s • x) -
              Y.truncatedTrace 3 r F Z σ η U (adjusted M hc) D x k h s) := by
  have h₅ : 5 ≤ 6 := by decide
  let M := Hexagon.Physical.family (trials_pos j)
  have hL : 0 < baseLength (trials j) := M.pos
  obtain ⟨P,hp,hf⟩ := synced_resolved h₅ hn hR hL (lt_min hδ (by norm_num : (0:ℝ) < 3/8))
  obtain ⟨hp,ht⟩ := lt_min_iff.mp hp
  refine ⟨P,hp,?_⟩
  obtain ⟨B,hB⟩ := HexCurve.family_curves hR j
  have hg i := (HexCurve.sampled P (hB i).chain (by linarith [P.pos])).2.2
  filter_upwards [hf,self_mem_nhdsWithin,(eventually_all.mpr hg).filter_mono nhdsWithin_le_nhds]
    with r hf (hr : 0 < r) hclear ρ hρ ε hε
  obtain ⟨α,hα,hstrict⟩ := strict_tolerance P hr ρ hρ
  obtain ⟨τ,hτ,hτ'⟩ := radial_accuracy (fun _ _ _ _ =>
    radial_control h₅ (by linarith : P.t + P.t < 1/2)) α (fun S e X h => (hα S e X h).1)
  obtain ⟨σ,ha⟩ := mixed_accuracy h₅ hr τ (fun S e X h => (hτ S e X h).1)
  obtain ⟨β,hβ,hdir⟩ := hex_direct_accuracy hr σ (fun S e X h => (ha S e X h).1)
  obtain ⟨η,Y,Z,F,hη,hη',hy,hu,hz,hh,hres,hsync,he⟩ := hf β
    (fun S e X h => (hβ S e X h).1) _ (lt_min hε (half_pos (P.pos.trans P.short)))
  obtain ⟨C,D,hc,H,hb⟩ := thin_band M hη
  have hsep : SeparatedSlots Y r Z σ η (adjusted M hc) D :=
    fun _ _ hw => Mesh.slot_dichotomy hη hu hb hdir (fun S e X h => (hβ S e X h).2) hres hw
  obtain ⟨U,hU⟩ := Mesh.place_tips h₅ hr ha hu (lt_min_iff.mp hη').2
  have hv := hU.three_visits hr ht
  have ha' : RefinesMixed P r α σ := by
    intro S e X h
    obtain ⟨hd,hle,rest⟩ := ha S e X h
    exact ⟨hd,hle.trans_le (hτ S e X h).2,rest⟩
  have hs := hv.shielded hU ha' hstrict hu
  refine ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,(lt_min_iff.mp hη').1,hy,hu,hz,hh,hb,?_,hU,hv,
    hv.models (by linarith),⟨⟨B,hB,hclear,fun E h => (hsync E h).some⟩⟩,hs,?_⟩
  · intro S e X h
    obtain ⟨hd,hle,rest⟩ := ha' S e X h
    exact ⟨hd,hle.trans (hα S e X h).2,rest⟩
  intro x k q hk
  have hc' := Mesh.trace_truncation_of_shielded (m:=3) h₅
    (fun S w hw hl _ => hs S w hw hl) H F x hk
  have ht' := (he (adjusted_away M hc) H x q).add (Mesh.tip_error H hsep F x q)
  have hs' := (ht'.add (hU.estimate ha H hη hb hu F x q)).add
    (hU.stationary_estimate hr ha hτ' H hb hu F x q)
  change Rate q (fun h s => M.unscaled C hn hR h (s • x) -
    Y.truncatedTrace 3 r F Z σ η U (adjusted M hc) D x k h s)
  simp_rw [observed M hn hR hc,show M.L = baseLength (trials j) from rfl]
  simpa only [sub_add_sub_cancel,hv.trace] using hs'.add hc'

end Polygon.Transfer.NormalForm.Sectors

