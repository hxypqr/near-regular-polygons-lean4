import Polygon.OrbitSpatialInputEstimate
import Polygon.OrbitSpatialOutputEstimate

/-! # The unpropagated sides of both truncation errors, uniformly on a moving arc -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CutOrder
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {w : Y.SlotWord S} {Z : Slab} {x : space N} {C D : Cutoff}
    {A : Finset (Fin (S.degree+1))}


open Coherent Shear.Billiard Shear.Billiard.Angular ContinuousLinearMap
open scoped ContDiff
variable {a b : ℝ}

def screensAt (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (z : space N) (h : ℝ) (i : Fin (m+4)) :=
  angleScreen z (Y.A.edge (w (atSlot ha i))) L (h^angleExponent (m+3))

def InitialPair (Y : Mesh P) (S : Window.Schedule (P.n+1)) (w : Y.SlotWord S)
    {A : Finset (Fin (S.degree+1))} (ha : A.card = m+4)
    (Z : Slab) (hc : Away C) (hd : Away D) (z : space N) (h : ℝ)
    (G : Coherent.Profile) (b a ρ q M : ℝ) (i : Fin (m+4)) :=
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  let F := Y.gates S w
  let K := body hn hR z
  let T := Y.passes Z hc hd K h S
  let U := Y.screensAt S w ha z h
  let tr := Retained z K ρ (h^angleExponent (m+3)) (passage ha (elapsed P S) i) b a
  (∀ p ξ, ‖(Y.barriers S w (previous j) * T j * reject (F j) (U i))
      (G.scaled h p ξ)‖ ≤ M*h^q*Coherent.weight ξ ∨ tr p (-ξ)) ∧
  (∀ p ξ, ‖adjoint (reject (F (previous k)) (U (i+1)) * CutOrder.front F T k)
      (G.scaled h p ξ)‖ ≤ M*h^q*Coherent.weight ξ ∨ tr p ξ)

omit [NeZero N] in
lemma arc_event {H : space N × ℝ → Prop} (x : space N)
    (he : ∀ᶠ v in 𝓝 (0:space N) ×ˢ 𝓝[>] (0:ℝ), H v) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ s ∈ Icc (0:ℝ) 1, H (h • s • x,h) := by
  obtain ⟨_,ha,_,hb,hab⟩ := eventually_prod_iff.mp he
  filter_upwards [along_arc x ha,hb] with h hu hv s hs
  exact hab (hu s hs) hv

set_option maxHeartbeats 950000 in
theorem initial_pairs (h₅ : 5 ≤ N) {ℓ : ℝ} (hw : w ∈ Y.surviving ℓ Z S)
    (ha : A.card = m+4) (hs : ∀ j ∈ A, Y.Shielded Z S w j) (hnn : ∀ j ∈ A, j+1 ∉ A)
    (hz : Confined Y.A P.radius (P.t+P.t) Z) (hc : Away C) (hd : Away D)
    (hb : 0 < b) (ha' : b ≤ a) (ht : InBandPass C D b a)
    (x : space N) (G : Coherent.Profile) (hf : ContDiff ℝ ∞ G.g)
    (hg : Function.support G.g ⊆ Metric.ball 0 1) (q : ℝ) :
    ∃ (ρ : ℝ) (M : Fin (m+4) → ℝ), 0 < ρ ∧ (∀ i, 0 ≤ M i) ∧
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h, ∀ s ∈ Icc (0:ℝ) 1, ∀ i,
      Y.InitialPair S w ha Z hc hd (h • s • x) h (G.dilate hh) b a ρ q (M i) i := by
  obtain ⟨ρ,hr,he⟩ := lifted_gaps h₅ hw ha hs hnn x (m+3)
  let J := Annulus.jetCost (charts N L).ncard
  choose M hM h₁ using fun i => (hs _ (CutOrder.marked ha i)).input_estimate hz (m+3)
    G hf hg J hb ha' q hc hd ht
  choose T hT h₂ using fun i => (hs _ (CutOrder.marked ha i)).output_estimate hz (m+3)
    G hf hg J hb ha' q hc hd ht
  refine ⟨ρ,fun i => M i + T (i+1),hr,fun i => add_nonneg (hM i) (hT _),?_⟩
  filter_upwards [he,arc_event x (eventually_all.mpr h₁),arc_event x (eventually_all.mpr h₂),
    along_arc x (normal_data hn hR),along_arc x (near_tables h₅ hR),along_arc x Y.fine.valid]
    with h hg' hu hv hn' ht' hy hh s hss i
  have hU (j : Fin (m+4)) := angleScreen_spec (h • s • x)
    (Y.A.edge (w (atSlot ha j))) L (show 0 < h^angleExponent (m+3) by positivity)
  obtain ⟨hL,hj,hk⟩ := hg' s hss i
  have hl := hL.1.le.trans hL.2.le
  have hu' := hu s hss i hh (hn' s hss) (ht' s hss) (hy s hss) hl (hU i) hj
  have hv' := hv s hss (i+1) hh (hn' s hss) (ht' s hss) (hy s hss) hl (hU (i+1)) hk
  constructor
  · intro p ξ
    refine (hu' p ξ).imp_left (fun h₃ => h₃.trans ?_)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (hT _)) (by positivity)) (Coherent.weight_nonneg _)
  intro p ξ
  refine (hv' p ξ).imp_left (fun h₃ => h₃.trans ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (hM _)) (by positivity)) (Coherent.weight_nonneg _)

end Polygon.Transfer.NormalForm.Sectors.Mesh
