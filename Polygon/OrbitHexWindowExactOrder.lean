import Polygon.OrbitHexWindowExactPool
import Polygon.OrbitHexWindowExactVisits

/-! # Identification of every surviving image with a unique marked model

The first visited vertex in a schedule depends on the basepoint.
Placing the second short arm at index 1 removes this cyclic ambiguity
without changing the marked phase or the signed diffraction product. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real OrbitMark Physical Transfer Transfer.Shear Transfer.Shear.Billiard

def recenter (D : Circuit 6 3) (a : Fin 3) : Circuit 6 3 where
  legs i := D.legs (a+i)
  joins i := by simp only [←add_sub_assoc,D.joins]
  strict i := by
    simp only [alpha,betaRay,←add_sub_assoc]
    exact D.strict (a+i)

lemma recenter_length (D : Circuit 6 3) (a : Fin 3) :
    totalLength (recenter D a).legs = totalLength D.legs := by
  funext x
  exact Equiv.sum_comp (Equiv.addLeft a) (fun i => (D.legs i).length x)

lemma recenter_weight (D : Circuit 6 3) (a : Fin 3) : (recenter D a).W = D.W := by
  have hh : (recenter D a).hits = D.hits :=
    Equiv.sum_comp (Equiv.addLeft a) (fun i => (D.legs i).word.length)
  rw [Circuit.W,Circuit.W,hh]
  congr 1
  simp only [recenter,alpha,betaRay,←add_sub_assoc]
  exact Equiv.prod_comp (Equiv.addLeft a)
    (fun i => diffraction 6 (alpha D.legs i) (betaRay D.legs i) / √((D.legs i).length 0))

theorem physical_order {K : Body} (hK : Regular 6 K) (j : Fin 12) (D : Circuit 6 3)
    (ht : ∀ i, Trajectory K (D.legs i) 0)
    (hl : totalLength D.legs 0 = baseLength (trials j)) :
    ∃! p : Fin 3 × Fin 48, (family (trials_pos j)).circuits p.2 = recenter D p.1 ∧
      (D.legs (p.1+1)).length 0 = segment j 1 := by
  obtain ⟨_,⟨f,hf,_⟩,hi,_⟩ := legs_forced_unrestricted j D.legs hl
  let a := f 1 - 1
  have ha : (D.legs (a+1)).length 0 = segment j 1 := by rw [show a+1=f 1 by simp [a],hf]
  have hp : AnchoredPath K j (recenter D a) :=
    ⟨by rw [recenter_length,hl],ha,fun i => ht (a+i)⟩
  obtain ⟨k,hk,hk'⟩ := hp.exhaustive hK
  refine ⟨(a,k),⟨hk,ha⟩,?_⟩
  rintro ⟨u,v⟩ ⟨hv,hu⟩
  have he : u = a := add_right_cancel (show u+1 = a+1 from hi (hu.trans ha.symm))
  subst u
  exact Prod.ext rfl (hk' v hv)

end Polygon.Hexagon.Packet

namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set OrbitMark OrbitFactor Shear Shear.Billiard Shear.Axis CutOrder
open Hexagon Hexagon.Packet Hexagon.Physical
variable {k : ℕ} {K : Body} {X : Fin (k+1) → Plane} {e : Fin (k+1) → Fin 6}
    {T : Fin (k+1) → ℝ} {j : Fin 12} {C : CornerPlan e T X} {hc : C.cuts.card = 3}
    {D : Circuit 6 3} {w : Fin 3 → List (Fin 6)}

theorem HexRealization.model (hK : Regular 6 K) (h : HexRealization hc K j D w)
    (hs : ∑ i, T i = baseLength (trials j)) :
    let M := Hexagon.Physical.family (trials_pos j)
    ∃! p : Fin 3 × Fin 48, M.circuits p.2 = recenter D p.1 ∧
      (D.legs (p.1+1)).length 0 = Hexagon.Packet.segment j 1 ∧
      M.length p.2 = ArmRecord.phaseLength (label hc) w ∧
      M.first p.2 = ArmRecord.first (label hc) w ∧ M.W p.2 = flux hc w := by
  let M := Hexagon.Physical.family (trials_pos j)
  have hl : totalLength D.legs 0 = baseLength (trials j) := by
    rw [←hs,←duration hc,totalLength]
    exact Finset.sum_congr rfl fun i _ => (h.exact i).time
  obtain ⟨p,⟨hp,hf⟩,hu⟩ := physical_order hK j D h.physical hl
  change M.circuits p.2 = _ at hp
  have he : M.length p.2 = ArmRecord.phaseLength (label hc) w := by
    rw [CircuitFamily.length,hp,recenter_length,h.motion]
  refine ⟨p,⟨hp,hf,he,?_,?_⟩,fun a h => hu a ⟨h.1,h.2.1⟩⟩
  · change M.first p.2 = _
    rw [CircuitFamily.first,he]
    rfl
  change M.W p.2 = _
  rw [CircuitFamily.W,hp,recenter_weight,h.weight]

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

