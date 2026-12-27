import Polygon.OrbitSpatialExactCatalog
import Polygon.OrbitSpatialExactAxisTrace

/-! # Two-dimensional trace integrals and bounds on additional visits -/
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

def AxisEstimates (hn : 3 ≤ N) (hR : Regular N R)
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
        Y.AxisComparison M r F Z σ η U hc D x

theorem AxisEstimates.truncated {M : CircuitFamily N (m+1) j}
    (H : AxisEstimates hn hR M) : TruncatedEstimates hn hR M := by
  obtain ⟨δ,hδ,ha⟩ := H
  refine ⟨δ,hδ,?_⟩
  intro P ht r hr
  obtain ⟨ρ,ε,hρ,hε,he⟩ := ha P ht r hr
  refine ⟨ρ,ε,hρ,hε,?_⟩
  intro η Y Z σ U F C D hc hs hη hη' hy hu hz hh hb ha hU hv eq x
  obtain ⟨hx,hm⟩ := he η Y Z σ U F C D hc hs hη hη' hy hu hz hh hb ha hU hv eq x
  exact ⟨hx,hm.truncated⟩

end Polygon.Transfer.NormalForm.Sectors

namespace Polygon.Transfer.Shear.Core.Arms
open OrbitMark OrbitMark.Closing Axis Order
variable {n : ℕ} [NeZero n] {K : Body}
    {W : Bool → Word ↥(space n)} {hn : 3 ≤ n} {hK : Regular n K}

def AxisData (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (H : ∀ c, Realized c (W c))
    (hn : 3 ≤ n) (hK : Regular n K) :=
  ∀ (d : ℕ) (_hd : 0 < d), d ≤ n → ∀ T : Layout n (4*(d*n)+3),
    T.chord = chordAt n d → T.start = (fun _ => 0) →
    ∀ S : Selection n (canonical h₅).available (Fin (4*(d*n)+3)),
      S.F = labels h₅ h₆ hK H T →
      ∀ {k : ℕ} (O : Fin k → Order n (4*(d*n)+3) (Fin (4*(d*n)+3))) (hk : 0 < k)
        (hg : ∀ i, (O i).legal S.F), Complete S.F O → IsolatedWindow h₅ hK S O →
        NormalForm.Sectors.AxisEstimates hn hK
          (family O S h₅ (by omega) hk hg)

variable {h₅ : 5 ≤ n} {h₆ : n ≠ 6} {H : ∀ c, Realized c (W c)}

theorem AxisData.truncated (h : AxisData h₅ h₆ H hn hK) : TruncatedData h₅ h₆ H hn hK := by
  intro d hd hdn T ht hz S hf k O hk hg hc I
  exact (h d hd hdn T ht hz S hf O hk hg hc I).truncated

end Polygon.Transfer.Shear.Core.Arms

