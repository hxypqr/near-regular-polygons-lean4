import Polygon.OrbitWordParamConeJetLocal

/-! # Compact all-order bounds on uncut two-point amplitudes -/


noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    {S : Set X} {V : Bool → Set Rays} {P : Bool → X → Rays}


theorem strict_amplitude (H : ∀ b, StrictBand T d (V b)) (hw : T-d < W.lo)
    (hc : IsCompact S) (hp : ∀ b, MapsTo (P b) S (V b))
    (hs : ∀ x ∈ S, ∀ᶠ v in 𝓝 x, ∀ b, ContDiffAt ℝ ∞ (P b) v)
    (hr : ∀ v, (P true v).2 = (P false v).2)
    {ε : ℝ} (hε : 0 < ε) (j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ S, ∀ h p t : ℝ, 0 < h → h ≤ 1 → ε ≤ |p| →
      ContDiffAt ℝ ∞ (W.exactAmplitude P h p t) v ∧
      ‖iteratedFDeriv ℝ j (W.exactAmplitude P h p t) v‖ ≤ M := by
  refine hc.induction_on (p:=fun S => ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ S, ∀ h p t : ℝ, 0 < h → h ≤ 1 → ε ≤ |p| →
      ContDiffAt ℝ ∞ (W.exactAmplitude P h p t) v ∧
      ‖iteratedFDeriv ℝ j (W.exactAmplitude P h p t) v‖ ≤ M) ?_ ?_ ?_ ?_
  · exact ⟨0,le_rfl,fun _ h => False.elim h⟩
  · rintro s t hst ⟨M,hM,hm⟩
    exact ⟨M,hM,fun x hx => hm x (hst hx)⟩
  · rintro s t ⟨A,hA,ha⟩ ⟨B,hB,hb⟩
    refine ⟨A+B,by positivity,?_⟩
    rintro x (hx|hx) h p t' hh hu hq
    · obtain ⟨hf,he⟩ := ha x hx h p t' hh hu hq
      exact ⟨hf,he.trans (le_add_of_nonneg_right hB)⟩
    obtain ⟨hf,he⟩ := hb x hx h p t' hh hu hq
    exact ⟨hf,he.trans (le_add_of_nonneg_left hA)⟩
  intro x hx
  obtain ⟨M,hM,hm⟩ := strict_amplitude_local H hw (fun b => hp b hx) (hs x hx) hr hε j
  exact ⟨_,mem_nhdsWithin_of_mem_nhds hm, M,hM,fun _ hu => hu⟩

end Polygon.Transfer.NormalForm.Cone.Slab


noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}


open Annulus
variable {X Y : Set Plane} {V : Bool → Set Rays} {T d a : ℝ} {W : Slab}

theorem wallReading_open (hX : IsCompact X) (hY : IsCompact Y)
    (hv : ∀ b, StrictBand T d (V b)) (ha : closedBall 0 a ⊆
      interior {z : space N | ∀ x y, ContDiffAt ℝ ∞ (siteScene i) (z,x,y)})
    (hp : ∀ b, MapsTo (wallReading i b) (closure (supportBox i X Y a)) (V b))
    (u : SceneDomain N) (hu : u ∈ closure (supportBox i X Y a)) :
    ∀ᶠ v in 𝓝 u, ∀ b, ContDiffAt ℝ ∞ (wallReading i b) v := by
  have hsub : closure (supportBox i X Y a) ⊆ closedBall 0 a ×ˢ X ×ˢ Y :=
    closure_minimal inter_subset_left (isClosed_closedBall.prod (hX.isClosed.prod hY.isClosed))
  have hs : ∀ᶠ v in 𝓝 u, ContDiffAt ℝ ∞ (siteScene i) v := by
    filter_upwards [continuousAt_fst.eventually
      (mem_interior_iff_mem_nhds.mp (ha (hsub hu).1))] with v h using h _ _
  obtain ⟨_,hr,hs'⟩ := (hv false).valid _ (hp false hu)
  have hc := hs.self_of_nhds.continuousAt
  obtain ⟨h₁,h₂⟩ := supportBox_polar hu hc hr hs'
  filter_upwards [hs,hc.snd.fst.eventually (open_polar.mem_nhds h₁),
    hc.snd.snd.eventually (open_polar.mem_nhds h₂)] with v h hx hy b
  exact (signedReads_smooth b hx hy).comp v h

end Polygon.Transfer.NormalForm.Sectors
