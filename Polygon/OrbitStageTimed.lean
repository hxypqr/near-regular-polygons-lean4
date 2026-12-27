import Polygon.OrbitStageSigned
import Polygon.OrbitStageForward

/-! # Consistent axis coordinates for each pair of nearby clock readings -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
variable {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}
    {C D : Cutoff} {h d : ℝ}

open Mesh CornerPlan Stage
open scoped Fin.CommRing
set_option maxHeartbeats 650000
variable {ℓ η : ℝ} {ρ : Accuracy P} {r : ℕ} {A : Stage.Spot Y Z ℓ η ρ S w}

variable {k : ℕ} [NeZero r] {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}
    {δ : Accuracy Q} {G : Tuned B Q ℓ η} {ι : Type}
open CornerCutoff



namespace Registry

def Timed (L d : ℝ) (f g : ℝ → ℝ) :=
  ∃ a : ℝ → ℝ, ∀ᵐ t ∂volume.restrict (Icc 0 L), f t ≠ 0 →
    |a t| ≤ d ∧ f t = g (a t) ∧ ∀ᵐ s ∂volume.restrict (Icc 0 L),
      (∀ b, |b| ≤ d → Wrap L t s (b-a t) → f s = g b) ∧
      (f s ≠ 0 → ∀ c, |c| ≤ 2*d → Wrap L t s c → a s - a t = c)

end Registry

namespace Scan
variable (U : Scan hn hR B) {E : Finset (Fin (U.Q.n+1))}
    {w₀ : U.grid.Y.SlotWord (U.grid.clock E)} (hw : included U.grid E w₀)
    {u : Fin ((U.grid.clock E).degree+1) → Beam.Image}

theorem timed (hp : (U.full.spot E w₀ hw).Fixed r) (I : U.Labels hw u)
    (hE : Isolated E)
    (H : ∀ E, Isolated E → Synced E (U.grid.clock E))
    (O : Mobile.Origins B U.grid.Y U.radius)
    (i : Fin k)
    (X₀ : ℝ → Fin ((U.grid.clock E).degree+1) → Plane)
    (he : ∀ t j, X₀ t j = O.X i t ((H E hE).sites j).val)
    (hx : Moves U.Q (U.grid.clock E) X₀)
    (hi : ∀ᵐ t ∂volume.restrict (Icc 0 B.L), ∀ j, X₀ t j ∈ interior R.pts) :
    Registry.Timed B.L (U.full.spot E w₀ hw).d (Mobile.clockWeight U.grid.F H O E w₀ i)
      (U.along hw I) := by
  let p := U.full.spot E w₀ hw
  let m := U.full.side E w₀ hw
  have hm : Sheet p m := U.full.check E w₀ hw
  have hf (t) : Mobile.clockWeight U.grid.F H O E w₀ i t =
      U.grid.F.gateProduct U.radius 0 (X₀ t) w₀ := by
    rw [Mobile.clockWeight,Mobile.registered,dif_pos hE]
    rw [show X₀ t = _ from funext (he t)]
  have h₁ := fun t (ht : t ∈ Icc 0 B.L) (h₀ : ∀ j, X₀ t j ∈ interior R.pts)
      (h : U.grid.F.gateProduct U.radius 0 (X₀ t) w₀ ≠ 0) =>
    Stage.timeline U.extended U.stable (NeZero.pos r) hp hm U.grid.F I
      U.grid.confined U.small U.grid.scale hx ht h₀ h
  choose! a ha hs using h₁
  refine ⟨a,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Icc,hi] with t ht h₀ h₂
  rw [hf] at h₂
  have hat := ha t ht h₀ h₂
  have hxt := hs t ht h₀ h₂ t ht h₀ (a t) hat (Or.inl (by ring))
  refine ⟨hat,?_,?_⟩
  · rw [hf,hxt]
    rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc,hi] with s ht' h₃
  constructor
  · intro b hb h₄
    rw [hf,hs t ht h₀ h₂ s ht' h₃ b hb h₄]
    rfl
  intro h₅ c hc hw
  rw [hf] at h₅
  have hxs := hs s ht' h₃ h₅ s ht' h₃ (a s) (ha s ht' h₃ h₅) (Or.inl (by ring))
  have hp' := fun {t : ℝ} => Stage.signed_interval (t:=t) U.extended U.stable (NeZero.pos r) hp hm U.grid.F I
    U.grid.confined U.small U.grid.scale hx
  rcases le_total c 0 with he|he
  · exact hp' ht h₀ h₂ s ht' h₃ _ _ c hxt hxs hc he hw
  have hw' : Wrap B.L s t (-c) := by
    rcases hw with hh|hh|hh
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inr (by linarith))
    exact Or.inr (Or.inl (by linarith))
  have hh := hp' ht' h₃ h₅ t ht h₀ _ _ (-c) hxs hxt (by rwa [abs_neg]) (by linarith) hw'
  linarith

theorem physical_timed (hp : (U.full.spot E w₀ hw).Fixed r) (I : U.Labels hw u)
    (hE : Isolated E) {A : PhysicalSamples B U.Q U.radius U.grid.clock} (ht : Tracked A)
    (i : Fin k) :
    Registry.Timed B.L (U.full.spot E w₀ hw).d
      (Mobile.clockWeight U.grid.F A.ordered (A.origins U.grid.Y) E w₀ i) (U.along hw I) :=
  U.timed hw hp I hE A.ordered (A.origins U.grid.Y) i (A.sites hE i)
    (fun _ _ => rfl) ((ht i).moves (A.ordered E hE))
    (((A.physical i).open_samples U.Q).mono fun _ h _ => h.2 _)

section
open Hexagon Hexagon.Physical
variable {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    (V : Scan hn hR (Hexagon.Physical.family (trials_pos j)))
    {A : HexSamples V.Q V.radius V.grid.clock}
    {E : Finset (Fin (V.Q.n+1))} {w₁ : V.grid.Y.SlotWord (V.grid.clock E)}
    (hw₁ : included V.grid E w₁)
    {u₁ : Fin ((V.grid.clock E).degree+1) → Beam.Image}

theorem hex_timed (hp : (V.full.spot E w₁ hw₁).Fixed 3) (I : V.Labels hw₁ u₁)
    (hE : Isolated E) (ht : HexTracked A) (i : Fin 48) :
    Registry.Timed (baseLength (trials j)) (V.full.spot E w₁ hw₁).d
      (Mobile.clockWeight V.grid.F A.ordered (A.origins V.grid.Y V.step) E w₁ i) (V.along hw₁ I) :=
  V.timed hw₁ hp I hE A.ordered (A.origins V.grid.Y V.step) i (A.sites hE i)
    (fun _ _ => rfl) ((ht i).moves (A.ordered E hE))
    (((A.physical i).open_samples V.Q).mono fun _ h _ => h.2 _)

end
end Scan
end Polygon.Transfer.NormalForm.Sectors.Unfold
