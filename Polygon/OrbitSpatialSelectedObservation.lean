import Polygon.OrbitSpatialSelectedTrace

/-! # Localized spectral observation with undivided higher-order products -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}
open Metric

open Shear Shear.Axis CornerPlan
variable {m j : ℕ} [NeZero m] {h₅ : 5 ≤ N}
    {B : Shear.Selection N (canonical h₅).available (Fin m)}
    {O : Fin j → Order N m (Fin m)}


theorem selected_trace (hn : 3 ≤ N) (I : IsolatedWindow h₅ hR B O)
    (hm : 3 ≤ m) (hj : 0 < j) (hg : ∀ i, (O i).legal B.F)
    {δ : ℝ} (hδ : 0 < δ) :
    let M := Order.family O B h₅ hm hj hg
    ∃ P : Subdivision hn hR (∑ i, B.length i), P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ ρ : Accuracy P, (∀ S e X, Reference P r S e X → 0 < ρ S e X) →
        ∀ ε : ℝ, 0 < ε → ∃ (η : ℝ) (Y : Mesh P) (Z : Slab)
          (σ : Accuracy P) (U : Y.Anchors) (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
          (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) ∧
          0 < η ∧ η < ε ∧ 4 * Y.ε ≤ r ∧ Y.ShortPair Z η ∧ Z.Supported ∧
          Confined Y.A P.radius (P.t+P.t) Z ∧ Mesh.InBand (adjusted M hc) D η ∧
          RefinesMixed P r ρ σ ∧ Y.Placed r Z σ η U ∧ ShieldedTerms Y r Z σ η U M ∧
          ∀ (x : space N) (q : ℝ), Rate q (fun h s =>
            M.unscaled C hn hR h (s • x) - Y.selectedTrace m r F Z σ η U (adjusted M hc) D x h s) := by
  obtain ⟨P,hp,r,hr,hf⟩ := shielded_trace hn I hm hj hg (lt_min hδ (by norm_num : (0:ℝ) < 1/2))
  refine ⟨P,(lt_min_iff.mp hp).1,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨τ,hτ,ht⟩ := radial_accuracy (fun _ _ _ _ =>
    radial_control h₅ (lt_min_iff.mp hp).2) ρ hρ
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,he⟩ :=
    hf τ (fun S e X h => (hτ S e X h).1) ε hε
  refine ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,?_,hU,hv,?_⟩
  · intro S e X h
    obtain ⟨hd,hle,rest⟩ := ha S e X h
    exact ⟨hd,hle.trans_le (hτ S e X h).2,rest⟩
  intro x q
  let M := Order.family O B h₅ hm hj hg
  have he' : Rate q (fun h s => M.unscaled C hn hR h (s • x) -
      Y.mixedTrace r F Z σ η U (adjusted M hc) D x h s) := by
    simp_rw [observed M hn hR hc x]
    exact he x q
  simpa only [M,sub_add_sub_cancel] using
    he'.add (hU.selected_estimate hr ha ht H hη hb hu m F x q)

end Polygon.Transfer.NormalForm.Sectors
