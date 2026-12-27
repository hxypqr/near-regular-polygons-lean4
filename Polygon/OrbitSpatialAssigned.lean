import Polygon.OrbitSpatialClassified
import Polygon.OrbitSpatialMixedLocalization

/-! # A classified finite sum representing the measurement up to arbitrary order -/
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


def Assigned (Y : Mesh P) (r : ℝ) (Z : Slab) (σ : Accuracy P) (η : ℝ)
    (U : Y.Anchors) (M : CircuitFamily N m j) :=
  ∀ S, ∀ w ∈ Y.tipSlots r Z σ η S, ∀ l ∈ Y.retainedSheets S w (U S w),
    let e := Y.A.edge ∘ w
    let T := elapsed P S
    let X := U S w
    ∃ hl : l ∈ sheets e T X,
      let G := CornerPlan.plan e T X hl
      G.Located R ∧ G.Classified R M ∧
      (¬G.Varies R → ∀ i ∈ G.cuts, i+1 ∉ G.cuts ∧ i-1 ∉ G.cuts)

theorem assigned_trace (hn : 3 ≤ N) (I : IsolatedWindow h₅ hR B O)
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
          RefinesMixed P r ρ σ ∧ Y.Placed r Z σ η U ∧ Assigned Y r Z σ η U M ∧
          ∀ (x : space N) (q : ℝ), Rate q (fun h s =>
            bandTrace (domain hn hR x h s) (adjusted M hc) h
              (Spectral.U (domain hn hR x h s) (∑ i, B.length i)) -
              Y.mixedTrace r F Z σ η U (adjusted M hc) D x h s) := by
  let M := Order.family O B h₅ hm hj hg
  obtain ⟨P,hp,r,hr,hf⟩ := mixed_localization h₅ hn hR B M M.pos
    (lt_min hδ (by norm_num : (0:ℝ) < 3/8))
  refine ⟨P,(lt_min_iff.mp hp).1,r,hr,?_⟩
  intro ρ hρ ε hε
  obtain ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,ha,hU,he⟩ := hf ρ hρ ε hε
  refine ⟨η,Y,Z,σ,U,F,C,D,hc,H,hη,hη',hy,hu,hz,hh,hb,ha,hU,?_,he⟩
  intro S w hw l hl
  obtain ⟨h,hd,hv⟩ := hU.radial hr hw hl
  exact ⟨h,hd,CornerPlan.classify I hm hj hg (elapsed_pos S) (elapsed_sum S) hd hv,
    fun hne _ hi => sparse_elapsed h₅ hd hne (lt_min_iff.mp hp).2 hi⟩

end Polygon.Transfer.NormalForm.Sectors

