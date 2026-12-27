import Polygon.OrbitUniqueMarked

/-! # Equality on the time circle as a test of physical markings -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Shear Shear.Billiard Ray
open scoped Classical Fin.CommRing
set_option maxHeartbeats 650000
variable {n m : ℕ} [NeZero n] [NeZero m] {R : Body} {L σ τ : ℝ}
    {D E : Circuit n m} {f g : ℝ → Plane} {A B : Leg n}

theorem FamilyCurve.exists_follows (D : Circuit n m) (hn : 3 ≤ n) (hR : Regular n R)
    (ht : ∀ i, Trajectory R (D.legs i) 0) (hl : totalLength D.legs 0 = L) :
    ∃ σ : ℝ, ∃ f, FamilyCurve.Follows σ R D L f :=
  ⟨0,FamilyCurve.periodic_curve hn hR D ht hl (fun i => (D.length_pos i).le)⟩

namespace Hit
variable {r k : ℕ} [NeZero r] {B : CircuitFamily n r k} {f : Fin k → ℝ → Plane} {same : Fin k → Fin k → Prop}
  {i j : Fin k} [Fact (0 < B.L)] {x y : AddCircle B.L}

theorem Rigid.related (h : Rigid B same) (hn : 3 ≤ n) (hR : Regular n R)
    (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    (he : ∀ t : AddCircle B.L, AddCircle.liftIoc B.L 0 (f i) (x+t) =
      AddCircle.liftIoc B.L 0 (f j) (y+t)) : same i j := by
  obtain ⟨b,_,hb⟩ := ((p i).shift_iff (p j) hn hR x y).mp he
  exact (h.1 i j).mpr ⟨b,hb⟩

theorem Rigid.primitive (h : Rigid B same) (hn : 3 ≤ n) (hR : Regular n R)
    (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    (he : ∀ t : AddCircle B.L, AddCircle.liftIoc B.L 0 (f i) (x+t) =
      AddCircle.liftIoc B.L 0 (f i) (y+t)) : x = y := by
  obtain ⟨b,hx,hb⟩ := ((p i).shift_iff (p i) hn hR x y).mp he
  simpa [h.2 i b hb,FamilyCurve.span] using hx

theorem Rigid.move (h : Rigid B same) (hn : 3 ≤ n) (hR : Regular n R)
    (p : ∀ i, FamilyCurve.Follows σ R (B.circuits i) B.L (f i))
    (x : AddCircle B.L) (he : same i j) :
    ∃ y : AddCircle B.L, ∀ t : AddCircle B.L,
      AddCircle.liftIoc B.L 0 (f i) (x+t) = AddCircle.liftIoc B.L 0 (f j) (y+t) := by
  obtain ⟨b,hb⟩ := (h.1 i j).mp he
  exact ⟨_,((p i).shift_iff (p j) hn hR x _).mpr ⟨b,(sub_add_cancel _ _).symm,hb⟩⟩

end Hit
end Polygon.Transfer.NormalForm.Sectors
