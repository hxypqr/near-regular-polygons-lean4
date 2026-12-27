import Polygon.OrbitHitIncidence
import Polygon.OrbitCoincideModel

/-! # Transporting each measured hit onto the periodic orbit -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Coherent.Moving
open Mesh CornerPlan Stage Unfold CutOrder CornerCutoff
open scoped Classical ContDiff Fin.CommRing
set_option maxHeartbeats 760000
variable {n r k : ℕ} [NeZero n] [NeZero r] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {E : Finset (Fin (P.n+1))}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {e : Fin (S.degree+1) → Fin n} {l : Fin (S.degree+1) → Beam.Image}
    {ℓ η : ℝ} {ρ : Accuracy P} {A : Stage.Spot Y Z ℓ η ρ S w}
    {B : CircuitFamily n r k} {Q : Subdivision hn hR B.L}

namespace Unfold.Scan
open Hit
variable {U : Scan hn hR B} [Fact (0 < B.L)] {σ : ℝ} {f : Fin k → ℝ → Plane}
  (H : ∀ E, Isolated E → Synced E (U.grid.clock E))
  (O : Mobile.Origins B U.grid.Y U.radius)
  {same : Fin k → Fin k → Prop}
  {E : Finset (Fin (U.Q.n+1))} {w : U.grid.Y.SlotWord (U.grid.clock E)}
  (hw : included U.grid E w) {u : Fin ((U.grid.clock E).degree+1) → Beam.Image}


lemma reads_at (hp : (U.full.spot E w hw).Fixed r) (I : U.Labels hw u) (hE : Isolated E)
    (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    (ht : ∀ i, LocalPath n R B.L (U.Q.t+U.Q.t) (f i))
    (ho : ∀ i, O.X i = FamilyCurve.sample U.Q (f i)) (i : Fin k) :
    ∀ᵐ t ∂volume.restrict (Icc 0 B.L), Mobile.clockWeight U.grid.F H O E w i t ≠ 0 →
      ∃ a : ℝ, |a| ≤ (U.full.spot E w hw).d ∧
        ReadsAt (B:=B) U.Q (H E hE)
          (Clock.sites (U.full.spot E w hw) (U.full.side E w hw) I)
          (U.full.spot E w hw).d (f i) (↑t - ↑a) := by
  let X₀ := fun t => observe (H E hE) (FamilyCurve.sample U.Q (f i) t)
  have hx := (ht i).moves (H E hE)
  have hf (t) : Mobile.clockWeight U.grid.F H O E w i t =
      U.grid.F.gateProduct U.radius 0 (X₀ t) w := by
    rw [Mobile.clockWeight,Mobile.registered,dif_pos hE,ho]
    rfl
  filter_upwards [ae_restrict_mem measurableSet_Icc,(p i).open_samples U.Q] with t ht' hi hw'
  rw [hf] at hw'
  obtain ⟨a,ha,hs⟩ := Stage.timeline U.extended U.stable (NeZero.pos r) hp
    (U.full.check E w hw) U.grid.F I U.grid.confined U.small U.grid.scale hx ht'
    (fun _ => hi.2 _) hw'
  refine ⟨a,ha,?_⟩
  intro b hb hI j
  obtain ⟨s,h₁,h₂⟩ := repr_time (L:=B.L) ((t:AddCircle B.L)-(a:AddCircle B.L)+(b:AddCircle B.L))
  have he (l) : X₀ s l =
      curve B.L (f i) ((t:AddCircle B.L)-↑a+↑b+offset U.Q (H E hE) l) := by
    rw [←h₂]
    exact sample_circle (p i) U.Q h₁ _
  have hi' (l) : X₀ s l ∈ interior R.pts := by rw [he]; exact hI l
  have h₃ : |b-a| < B.L := by
    have h₄ := (U.narrow hw hp I).1
    rw [abs_le] at ha hb
    rw [abs_lt]
    constructor <;> linarith [ha.1,ha.2,hb.1,hb.2]
  have h₅ := wrap_of_eq ht' h₁ h₃ (by rw [h₂,AddCircle.coe_sub]; abel)
  exact (he j).symm.trans (congrFun (hs s h₁ hi' b hb h₅) j)

lemma active_at (I : U.Labels hw u) (hE : Isolated E)
    (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    (ho : ∀ i, O.X i = FamilyCurve.sample U.Q (f i))
    {b : ℝ} (hg : U.along hw I b ≠ 0)
    (j : Fin k) (y : AddCircle B.L)
    (he : ∀ l, curve B.L (f j) (y+↑b+offset U.Q (H E hE) l) =
      Clock.sites (U.full.spot E w hw) (U.full.side E w hw) I b l) :
    ∃ t ∈ Icc 0 B.L, Mobile.clockWeight U.grid.F H O E w j t ≠ 0 := by
  obtain ⟨t,ht,he'⟩ := repr_time (L:=B.L) (y+(b:AddCircle B.L))
  have hX : (fun l => O.X j t ((H E hE).sites l).val) =
        Clock.sites (U.full.spot E w hw) (U.full.side E w hw) I b := by
    funext l
    rw [ho,sample_circle (p j) U.Q ht,he']
    exact he l
  refine ⟨t,ht,?_⟩
  rw [Mobile.clockWeight,Mobile.registered,dif_pos hE]
  change U.grid.F.gateProduct U.radius 0 (fun l => O.X j t ((H E hE).sites l).val) w ≠ 0
  rw [hX]
  exact hg

end Unfold.Scan
end Polygon.Transfer.NormalForm.Sectors
