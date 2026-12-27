import Polygon.OrbitSpatialMidpoint

/-! # Remaining estimates at stationary cuts, with independent spatial and time tolerances -/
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
variable {m j : ℕ} {h₅ : 5 ≤ N}
    {B : Shear.Selection N (canonical h₅).available (Fin (m+1))}
    {O : Fin j → Order N (m+1) (Fin (m+1))}



def StationaryEstimates (hn : 3 ≤ N) (hR : Regular N R)
    (M : CircuitFamily N (m+1) j) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ (P : Subdivision hn hR M.L), P.t+P.t < δ → ∀ r : ℝ, 0 < r →
    ∃ (ρ : Accuracy P) (ε : ℝ), (∀ S e X, Reference P r S e X → 0 < ρ S e X) ∧ 0 < ε ∧
    ∀ (η : ℝ) (Y : Mesh P) (Z : Slab) (σ : Accuracy P) (U : Y.Anchors)
      (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1))
      (C D : Cutoff) (hc : Away C), Surrounds D (adjusted M hc) →
      0 < η → η < ε → 4 * Y.ε ≤ r → Y.ShortPair Z η → Z.Supported →
      Confined Y.A P.radius (P.t+P.t) Z → Mesh.InBand (adjusted M hc) D η →
      RefinesMixed P r ρ σ → Y.Placed r Z σ η U → ShieldedTerms Y r Z σ η U M →
      (∀ (x : space N) (q : ℝ), Rate q (fun h s =>
        M.unscaled C hn hR h (s • x) - Y.selectedTrace (m+1) r F Z σ η U (adjusted M hc) D x h s)) →
      ∀ x, Y.ExcessBounds (m+1) r Z σ η U (adjusted M hc) D x ∧
        Y.MidpointComparison M r F Z σ η U hc D x

theorem StationaryEstimates.approximation (I : IsolatedWindow h₅ hR B O)
    (hm : 3 ≤ m+1) (hj : 0 < j) (hg : ∀ i, (O i).legal B.F)
    (hi : ∀ i, inward ((Order.family O B h₅ hm hj hg).circuits i))
    (H : StationaryEstimates hn hR (Order.family O B h₅ hm hj hg)) :
    ∃ (C : Cutoff) (_ : Away C), (Order.family O B h₅ hm hj hg).Approximation C hn hR := by
  obtain ⟨δ,hδ,hδ'⟩ := H
  obtain ⟨P,hp,r,hr,hf⟩ := selected_trace hn I hm hj hg hδ
  obtain ⟨ρ,ε,hρ,hε,ht⟩ := hδ' P hp r hr
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,hs,hη,hη',hy,hu,hz,hh,hb,ha,hU,hv,he⟩ := hf ρ hρ ε hε
  refine ⟨C,hc,?_⟩
  intro x
  obtain ⟨hx,hm'⟩ := ht η Y Z σ U F C D hc hs hη hη' hy hu hz hh hb ha hU hv he x
  have hx' := Mesh.leading_estimate hv hh (adjusted_away _ hc) hs.away F x hx
  have hf' := ((he x (target (m+1))).add hx').add (hm'.rate h₅ hi)
  obtain ⟨A,hA⟩ := hf'
  refine ⟨A,?_⟩
  filter_upwards [hA] with h ha' s hs'
  have ht' := ha' s hs'
  simp only [target,Nat.cast_succ] at ht' ⊢
  apply le_trans _ ht'
  apply le_of_eq
  congr 1
  rw [sub_add_sub_cancel]
  exact (sub_add_sub_cancel _ _ _).symm

end Polygon.Transfer.NormalForm.Sectors
