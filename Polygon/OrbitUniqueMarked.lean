import Polygon.OrbitUniqueRigid
import Polygon.OrbitHexWindowExactOrder
import Polygon.OrbitShearFamily

/-! # Rigid time markings in both physical experiments -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology MeasureTheory Tail OrbitMark OrbitFactor
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open CornerPlan Shear Shear.Billiard Ray
open scoped Classical Fin.CommRing
set_option maxHeartbeats 650000
variable {n m : ℕ} [NeZero n] [NeZero m] {R : Body} {L σ τ : ℝ}
    {D E : Circuit n m} {f g : ℝ → Plane} {A B : Leg n}

namespace Hit
variable {r k : ℕ} [NeZero r]

theorem rigid_general {U : Piece n → Prop} (h₅ : 5 ≤ n) (S : Shear.Selection n U (Fin r))
    (O : Fin k → Shear.Order n r (Fin r)) (hr : 3 ≤ r) (hk : 0 < k)
    (hg : ∀ i, (O i).legal S.F) :
    Rigid (Shear.Order.family O S h₅ hr hk hg) (Mark.Cyclic h₅ S O) := by
  refine ⟨fun i j => Mark.cyclic_iff h₅ S O i j,?_⟩
  intro i b he
  have hb : (O i).legs h₅ S 0 = (O i).legs h₅ S b := by
    simpa only [zero_add] using
      (show (O i).legs h₅ S 0 = (O i).legs h₅ S (0+b) from he 0)
  by_contra hn
  apply S.dis ((O i).lab.injective.ne hn)
  have ha : (S.leg ((O i).lab b)).length 0 = (S.leg ((O i).lab 0)).length 0 := by
    rw [← ((O i).isCopy h₅ S b).length h₅,← ((O i).isCopy h₅ S 0).length h₅,hb]
  refine ⟨1,?_⟩
  change (S.leg ((O i).lab b)).length 0 ^ 2 = (S.leg ((O i).lab 0)).length 0 ^ 2 * (1:ℝ)^2
  rw [ha,one_pow,mul_one]

open Hexagon Hexagon.Physical

private lemma family_anchored (hR : Regular 6 R) (j : Fin 12) (i : Fin 48) :
    AnchoredPath R j ((Hexagon.Physical.family (trials_pos j)).circuits i) := by
  change AnchoredPath R j (Physical.oriented (trials_pos j) (order48 i).1 (order48 i).2)
  unfold Physical.oriented
  dsimp only
  split
  · exact (anchored_placement hR j _ _).reverse hR
  exact anchored_placement hR j _ _

theorem rigid_hex (hR : Regular 6 R) (j : Fin 12) :
    Rigid (Hexagon.Physical.family (trials_pos j)) Eq := by
  let M := Hexagon.Physical.family (trials_pos j)
  have hz (i k : Fin 48) (b : Fin 3)
      (h : ∀ t, (M.circuits k).legs t = (M.circuits i).legs (t+b)) :
      b = 0 := by
    have hi := family_anchored hR j i
    have hk := family_anchored hR j k
    obtain ⟨_,_,hu,_⟩ := legs_forced_unrestricted j (M.circuits i).legs hi.length
    have he : (1:Fin 3) = 1+b := by
      apply hu
      change ((M.circuits i).legs 1).length 0 = ((M.circuits i).legs (1+b)).length 0
      rw [←h 1]
      exact hi.anchored.trans hk.anchored.symm
    exact add_left_cancel (he.symm.trans (add_zero _).symm)
  refine ⟨?_,fun i => hz i i⟩
  intro i k
  constructor
  · rintro rfl
    exact ⟨0,fun t => by rw [add_zero]⟩
  rintro ⟨b,he⟩
  obtain rfl := hz i k b he
  have hh : M.circuits k = M.circuits i :=
    Physical.circuit_ext (funext fun t => by simpa only [add_zero] using he t)
  exact ((family_anchored hR j i).exhaustive hR).unique rfl hh

end Hit
end Polygon.Transfer.NormalForm.Sectors
