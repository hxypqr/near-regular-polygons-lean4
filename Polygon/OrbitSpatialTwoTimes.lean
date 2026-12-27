import Polygon.OrbitSpatialMerged
import Polygon.OrbitSpatialDoubleMesh

/-! # Reduction to exterior cuts separated by one or two short time steps -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N] {K : Body} {C D : Cutoff}
    {A : Layout N} {W : Slab} {p : space N} {h t a : ℝ}

variable {R : Body} {r L : ℝ} {hn : 3 ≤ N} {hR : Regular N R} {P : Subdivision hn hR L}
    {ι : Type}



theorem two_times (h₅ : 5 ≤ N) (hn : 3 ≤ N) (hR : Regular N R)
    {δ : ℝ} (hL : 0 < L) (hδ : 0 < δ) :
    ∃ P : Subdivision hn hR L, P.t + P.t < δ ∧ ∃ r : ℝ, 0 < r ∧
      ∀ η : ℝ, 0 < η → ∃ (Y : Mesh P) (Z : Slab)
        (F : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)),
        Y.ε < η ∧ (∀ i, ¬ Y.nearTip r i → ∀ x ∈ Y.A.supports i, InteriorCut N (r/2) x) ∧
        Z.Supported ∧ Confined Y.A P.radius (P.t+P.t) Z ∧
        P.t-η < Y.W.lo ∧ Y.W.hi < P.t+η ∧ P.t+P.t-η < Z.lo ∧ Z.hi < P.t+P.t+η ∧
        ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient) {C D : Cutoff}
          (hc : Away C) (hd : Surrounds D C) (x : space N) (q : ℝ),
          Rate q (fun h s => bandTrace (domain hn hR x h s) C h (Spectral.U (domain hn hR x h s) L) -
            Y.merged b r F Z hc hd.away x h s) := by
  obtain ⟨P,hp,r,hr,he⟩ := double_meshes h₅ hn hR hL hδ
  refine ⟨P,hp,r,hr,fun η hη => ?_⟩
  obtain ⟨Y,Z,hε,hY,hh,hZ,hc,h₁,h₂,h₃,h₄⟩ := he η hη
  obtain ⟨F,hF⟩ := Y.merged_rate hh
  refine ⟨Y,Z,F,hY,fun _ hi _ hx => Y.far_support hε hi hx,hZ,hc,h₁,h₂,h₃,h₄,?_⟩
  intro ι b C D hu hd x q
  exact hF b hc.captures hu hd x q

end Polygon.Transfer.NormalForm.Sectors
