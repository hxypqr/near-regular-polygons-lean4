import Polygon.OrbitStageRead
import Polygon.OrbitStageMobile

/-! # Matching the kinematics of the physical observations -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Metric
open scoped Classical
set_option maxHeartbeats 700000
variable {n m k : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L ℓ η : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane}

namespace Stage

open scoped Fin.CommRing
open Shear Shear.Billiard

def Kinematic (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1))
    (X : Fin (S.degree+1) → Plane) : Prop :=
  ∃ v : Fin (S.degree+1) → Plane, ∀ i, Segment n (X (previous i)) (X i)
    (v (previous i)) (v i) (elapsed P S i)

theorem code (hz : Confined Y.A P.radius (P.t+P.t) Z) (hs : Y.ShortPair Z η)
    (hη : η ≤ P.radius) (hε : 4 * Y.ε ≤ ℓ)
    (ho : ∀ i, ¬Y.nearTip ℓ (w i) ∧ X i ∈ interior R.pts ∧ (Y.A.m (w i)).f (X i) ≠ 0)
    (hk : Kinematic P S X) : HasCode Y ℓ S w := by
  have ha (i) : X i ∈ Y.A.supports (w i) := subset_tsupport _ (ho i).2.2
  obtain ⟨v,hv⟩ := hk
  have hu (i) := read_segment hz hs hη (ha i) (ho _).2.1 (ho i).2.1 (hv i)
  unfold Read at hu
  choose u he hf using hu
  refine ⟨u,X,⟨?_,he,?_⟩,ha⟩
  · intro i
    refine ⟨?_,fun j => (Y.far_support hε (ho i).1 (ha i) j).le⟩
    rw [regular_zero _ hR]
    exact interior_subset (ho i).2.1
  intro i
  obtain ⟨_,a,_,ha,_,h₁⟩ := hf i
  obtain ⟨b,_,hb,_,h₂,_⟩ := hf (i+1)
  rw [previous_sub,add_sub_cancel_right] at h₂
  exact aligned ha hb h₁ h₂

theorem common (h₅ : 5 ≤ n) (hℓ : 0 < ℓ) (ht : P.t+P.t < 1/2) :
    ∃ ρ : Accuracy P, Disperses ℓ ρ ∧
    ∀ᶠ η in 𝓝[>] (0:ℝ), η ≤ P.radius ∧ ∀ {Y : Mesh P} {Z : Slab},
      4 * Y.ε ≤ ℓ → Y.ShortPair Z η → Ready Y Z ℓ η ρ ∧ Prescribed Y Z ℓ η ρ := by
  obtain ⟨ρ,hρ,hd,hr⟩ := decay h₅ hℓ ht
  refine ⟨ρ,hd,?_⟩
  filter_upwards [hr,prescribed h₅ hℓ ρ hρ,
    (eventually_le_nhds (P.pos.trans P.short)).filter_mono nhdsWithin_le_nhds]
    with η hu hv hη
  exact ⟨hη,fun hε hs => ⟨hu hε hs,hv hs⟩⟩

section
variable [NeZero m] {B : CircuitFamily n m k} {Q : Subdivision hn hR B.L}
    {Y : Mesh Q} {T : Finset (Fin (Q.n+1)) → Window.Schedule (Q.n+1)}
    {E : Finset (Fin (Q.n+1))} {w : Y.SlotWord (T E)} {A : PhysicalSamples B Q ℓ T}

def Fitted (A : PhysicalSamples B Q ℓ T) :=
  ∀ E (he : Isolated E) i t, t ∈ Ioo 0 B.L → (∀ j, A.sites he i t j ∈ interior R.pts) →
    Kinematic Q (T E) (A.sites he i t)

theorem physical_code (hz : Confined Y.A Q.radius (Q.t+Q.t) Z) (hs : Y.ShortPair Z η)
    (hη : η ≤ Q.radius) (hε : 4 * Y.ε ≤ ℓ)
    (hk : Fitted A) {i : Fin k} (hp : A.Passage Y E w i) :
    HasCode Y ℓ (T E) w := by
  obtain ⟨he,t,ht,hp⟩ := hp
  exact code hz hs hη hε hp (hk E he i t ht (fun j => (hp j).2.1))

end

section
open Hexagon Hexagon.Physical
variable {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R} {j : Fin 12}
    {P : Subdivision hn hR (baseLength (trials j))} {Y : Mesh P}
    {T : Finset (Fin (P.n+1)) → Window.Schedule (P.n+1)}
    {E : Finset (Fin (P.n+1))} {w : Y.SlotWord (T E)} {A : HexSamples P ℓ T}

def HexFitted (A : HexSamples P ℓ T) :=
  ∀ E (he : Isolated E) i t, t ∈ Ioo 0 (baseLength (trials j)) →
    let V := (A.ordered E he).read (HexCurve.sample P (A.route i) t)
    (∀ l, V l ∈ interior R.pts) → Kinematic P (T E) V

theorem hex_code (hz : Confined Y.A P.radius (P.t+P.t) Z) (hs : Y.ShortPair Z η)
    (hη : η ≤ P.radius) (hε : 4 * Y.ε ≤ ℓ)
    (hk : HexFitted A) {i : Fin 48} (hp : A.Passage Y E w i) :
    HasCode Y ℓ (T E) w := by
  obtain ⟨he,t,ht,hp⟩ := hp
  exact code hz hs hη hε hp (hk E he i t ht (fun l => (hp l).2.1))

end

theorem partition {ρ : Accuracy P} (hr : Ready Y Z ℓ η ρ) (hp : Prescribed Y Z ℓ η ρ)
    (hw : w ∈ Y.surviving ℓ Z S)
    (h : ∀ A : Spot Y Z ℓ η ρ S w, A.Varying ∨ A.Fixed m) :
    (∃ A : Spot Y Z ℓ η ρ S w, A.Fixed m) ∨
      (¬HasCode Y ℓ S w ∧ ∃ A : Spot Y Z ℓ η ρ S w, A.Varying) := by
  by_cases hc : HasCode Y ℓ S w
  · obtain ⟨A,hA⟩ := hp S w hc
    exact .inl ⟨A,(h A).resolve_left hA⟩
  obtain ⟨A⟩ := hr S w hw
  rcases h A with hv|hf
  · exact .inr ⟨hc,A,hv⟩
  exact .inl ⟨A,hf⟩

end Stage
end Polygon.Transfer.NormalForm.Sectors
