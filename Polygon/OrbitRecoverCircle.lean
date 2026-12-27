import Polygon.OrbitRecoverFold
import Polygon.OrbitHitClock
import Polygon.OrbitUniqueMatch

/-! # Simultaneous recovery of all sites on one physical time circle -/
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


variable [Fact (0 < L)] {σ : ℝ} {D : Circuit n r}

lemma FamilyCurve.Follows.rotate_to {D' : Circuit n r} {f : ℝ → Plane}
    (hf : FamilyCurve.Follows σ R D' L f) (hn : 3 ≤ n) (hR : Regular n R)
    (a : Fin r) (ha : ∀ i, D'.legs i = D.legs (i+a)) (o : AddCircle L) :
    ∃ τ g, FamilyCurve.Follows τ R D L g ∧
      ∃ x : AddCircle L, ∀ t : AddCircle L, AddCircle.liftIoc L 0 g (o+t) =
         AddCircle.liftIoc L 0 f (x+t) := by
  have ht (i) : Trajectory R (D.legs i) 0 := by
    obtain ⟨p,hp,_⟩ := hf.route
    have h := (hp (i-a)).trajectory hn hR
    rwa [ha,sub_add_cancel] at h
  have hl : totalLength D.legs 0 = L := by
    rw [←hf.length,totalLength,totalLength]
    simp only [ha]
    exact (Equiv.sum_comp (Equiv.addRight a) (fun i => (D.legs i).length 0)).symm
  obtain ⟨τ,g,hg⟩ := FamilyCurve.exists_follows D hn hR ht hl
  exact ⟨τ,g,hg,_,(hg.shift_iff hf hn hR o _).mpr ⟨a,(sub_add_cancel _ _).symm,ha⟩⟩

lemma Mesh.Seed.hits_at (I : Mesh.Seed P S (Y.A.edge ∘ w) A.center l)
    (H : Synced E S) (hm : Sheet A m) (hv : I.G.Visible) (hc : I.G.cuts.card = r)
    (ha : ∀ i, ExactArm (label hc i) (label hc (i+1)) (start hc i) (last hc i)
      (CornerPlan.length hc i) (I.joined.arm hc i) (D.legs i))
    {f : ℝ → Plane} (hf : FamilyCurve.Follows σ R D L f)
    (b : ℝ) (hb : |b| ≤ A.d) (j : Fin (S.degree+1)) :
    AddCircle.liftIoc L 0 f (Hit.origin hc H + ↑b + Hit.offset P H j) =
      Clock.sites A m I b j := by
  have hd := (Y.positive.trans A.short.1).trans A.margin
  have hw := hm.2.self_of_nhds
  rw [regular_zero hn hR] at hw
  obtain ⟨i,d,hd',rfl⟩ := Hit.blocks hc j
  obtain ⟨p,hp,_⟩ := hf.route
  obtain ⟨ht,he⟩ := I.joined.sample_fold hc hn hR I.located hv i (ha i) (hp i) d hd'
    (hm.1 _) (hw _) hb hd
  rw [add_right_comm,Hit.slot_time hc H (D:=D) (fun i => (ha i).time),add_assoc,←AddCircle.coe_add]
  exact (hf.at_arm hn hR (hp i) ht).trans he

end Polygon.Transfer.NormalForm.Sectors
