import Polygon.OrbitHexWindowExactCuts
import Polygon.OrbitSpatialCornerTrace

/-! # Elimination of direct developments at the twelve hexagon frequencies

The doubled-displacement obstruction replaces the square classes over
the general cyclotomic ground field. The moving-domain integration and
the simultaneous choice of observation band are the physical ones. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon Hexagon.Physical Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Shear Shear.Billiard CornerRate Cone.Slab Cone.Slab.Slice
variable {R : Body} {r : ℝ} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))}

lemma Reference.hex_control {S : Window.Schedule (P.n+1)}
    {e : Fin (S.degree+1) → Fin 6} {X : Fin (S.degree+1) → Plane}
    (hr : 0 < r) (h : Reference P r S e X) (hd : DirectArrival e (elapsed P S) X) :
    ∀ᶠ d in 𝓝 (0:ℝ), DirectControl hn hR e (elapsed P S) X d := by
  have h₅ : 5 ≤ 6 := by decide
  have hw : ∀ᶠ d in 𝓝 (0:ℝ), DirectWalls hn hR e (elapsed P S) X d := by
    unfold DirectWalls
    rw [eventually_all_finset]
    intro l hl
    have ht := h.timed_images h₅ hr hd hl
    have hv := hex_variation (elapsed_pos S) (elapsed_sum S) hr h.1 ht
    obtain ⟨i,hi⟩ := hv.uniform hr h.1 ht (elapsed_pos S)
    obtain ⟨δ,hδ,hf⟩ := hi.interior
    exact (eventually_lt_nhds hδ).mono fun d hd => ⟨i,hf.shrink hd.le⟩
  obtain ⟨ρ,d,hρ,hδ,hp⟩ := Beam.prepare h₅ (normal_data hn hR).self_of_nhds _
    (h.ordinary hr hd)
  filter_upwards [hw,eventually_lt_nhds hρ,eventually_lt_nhds hδ] with a ha h₁ h₂
  exact ⟨ha,hp.shrink h₁.le h₂.le⟩

theorem hex_direct_accuracy (hr : 0 < r) (ρ : Accuracy P)
    (hρ : ∀ S e X, Reference P r S e X → 0 < ρ S e X) :
    ∃ σ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < σ S e X ∧ σ S e X < ρ S e X) ∧
      FitsDirect P r σ := by
  classical
  have he (S : Window.Schedule (P.n+1)) (e : Fin (S.degree+1) → Fin 6)
      (X : Fin (S.degree+1) → Plane) :
      ∃ d : ℝ, Reference P r S e X → (0 < d ∧ d < ρ S e X) ∧
        (DirectArrival e (elapsed P S) X → DirectControl hn hR e (elapsed P S) X d) := by
    by_cases h : Reference P r S e X
    · have hp := hρ _ _ _ h
      by_cases hd : DirectArrival e (elapsed P S) X
      · have hm := ((eventually_lt_nhds hp).and
          (h.hex_control hr hd)).filter_mono (nhdsWithin_le_nhds (s:=Ioi 0))
        obtain ⟨d,hd₀,hd₁,hc⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), 0 < d from
          self_mem_nhdsWithin).and hm).exists
        exact ⟨d,fun _ => ⟨⟨hd₀,hd₁⟩,fun _ => hc⟩⟩
      exact ⟨_,fun _ => ⟨⟨half_pos hp,half_lt_self hp⟩,fun he => (hd he).elim⟩⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose σ hs using he
  exact ⟨σ,fun S e X h => (hs S e X h).1,fun S e X h => (hs S e X h).2⟩

theorem hex_corner_trace (hn : 3 ≤ 6) (hR : Regular 6 R) (j : Fin 12)
    {δ : ℝ} (hδ : 0 < δ) :
    let M := Hexagon.Physical.family (trials_pos j)
    ∃ P : Subdivision hn hR (baseLength (trials j)), P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ ε : ℝ, 0 < ε → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
          (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) ∧
          0 < η ∧ η < ε ∧ 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧
          Confined Y.A P.radius (P.t+P.t) Z ∧ Mesh.InBand (adjusted M hc) D η ∧
          ∀ (x : space 6) (q : ℝ), Rate q (fun h s =>
            M.unscaled C hn hR h (s • x) -
              Y.tipSum r F Z ρ η (adjusted M hc) D x h s) := by
  have h₅ : 5 ≤ 6 := by decide
  let M := Hexagon.Physical.family (trials_pos j)
  have hL : 0 < baseLength (trials j) := M.pos
  obtain ⟨P,hp,r,hr,hf⟩ := resolved_trace h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨σ,hσ,hs⟩ := hex_direct_accuracy hr ρ hρ
  obtain ⟨η,Y,Z,F,hη,hη',hy,hu,hz,hc,hv,he⟩ := hf σ
    (fun S e X h => (hσ S e X h).1) ε hε
  obtain ⟨C,D,ha,H,hb⟩ := thin_band M hη
  have hsep : SeparatedSlots Y r Z ρ η (adjusted M ha) D :=
    fun _ _ hw => Mesh.slot_dichotomy hη hu hb hs (fun S e X h => (hσ S e X h).2) hv hw
  refine ⟨η,Y,Z,F,C,D,ha,H,hη,hη',hy,hu,hz,hc,hb,fun x q => ?_⟩
  change Rate q (fun h s => M.unscaled C hn hR h (s • x) - Y.tipSum r F Z ρ η (adjusted M ha) D x h s)
  simp_rw [observed M hn hR ha,show M.L = baseLength (trials j) from rfl]
  simpa only [sub_add_sub_cancel] using
    (he (adjusted_away M ha) H x q).add (Mesh.tip_error H hsep F x q)

end Polygon.Transfer.NormalForm.Sectors
