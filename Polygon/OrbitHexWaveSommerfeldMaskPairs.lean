import Polygon.OrbitHexWaveSommerfeldMaskMove
import Polygon.OrbitSpatialCoherentOverlap

/-! The two packet tests with smooth interface factors. All hard support
projections telescope out except for one exterior contraction. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CutOrder
open Real MeasureTheory Hexagon.Packet Hexagon.Packet.Spectral Angular
variable {n r : ℕ} [NeZero r] {s : Finset (Fin (n+1))}
    (ha : s.card = r) (F : Fin (n+1) → FilterMask)
    (P K X : Fin (n+1) → Op)

def front (i : Fin (n+1)) : Op := K i * (F i).multiplier

def back (i : Fin (n+1)) : Op := (F (previous i)).multiplier * K i

def reject (a b : FilterMask) : Op := a.multiplier * (1-b.multiplier)

variable (hp : ∀ j, (F j).multiplier * P j = (F j).multiplier)
    (hx : ∀ j, X j = P (previous j) * front F K j)

include hp hx in
theorem relay (i : Fin r) :
    (F (atSlot ha i)).multiplier * (follow ha X i).prod =
      (follow ha (back F K) i).prod * (F (previous (atSlot ha (i+1)))).multiplier := by
  refine slide_follow ha (fun j => (F j).multiplier) X (back F K) ?_ i
  intro j
  rw [hx,←mul_assoc,hp,front,back,mul_assoc]

lemma commute_reject (a b : FilterMask) :
    reject a b = (1-b.multiplier) * a.multiplier := by
  rw [reject,mul_sub,sub_mul,mul_one,one_mul,commute_filters]

include hp hx in
theorem outside_first (i : Fin r) (v : FilterMask) :
    X (atSlot ha i) * (1-v.multiplier) * (follow ha X i).prod * X (atSlot ha (i+1)) =
      P (previous (atSlot ha i)) *
        ((K (atSlot ha i) * reject (F (atSlot ha i)) v) *
        ((follow ha (front F K) i).prod * front F K (atSlot ha (i+1)))) := by
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  have hs := slide_follow ha (fun j => (F j).multiplier) (front F K) (back F K)
    (fun l => (mul_assoc _ _ _).symm) i
  have ht : (F j).multiplier * (follow ha X i).prod * X k =
      (F j).multiplier * (follow ha (front F K) i).prod * front F K k := by
    unfold j k
    rw [relay ha F P K X hp hx,hs,hx (atSlot ha (i+1)),mul_assoc,
      ←mul_assoc (F _).multiplier,hp,mul_assoc]
  have h₁ : X j * (1-v.multiplier) =
      P (previous j) * (K j * (1-v.multiplier)) * (F j).multiplier := by
    rw [hx,front,mul_assoc,mul_assoc,←reject,commute_reject,mul_assoc,mul_assoc]
  rw [h₁,mul_assoc _ (F j).multiplier,mul_assoc _ ((F j).multiplier * _),ht,commute_reject]
  simp only [j,k,mul_assoc]

include hp hx in
theorem outside_last (i : Fin r) (v u : FilterMask) :
    X (atSlot ha i) * v.multiplier * (follow ha X i).prod * (1-u.multiplier) *
        X (atSlot ha (i+1)) =
      P (previous (atSlot ha i)) *
        ((K (atSlot ha i) * v.multiplier * (follow ha (back F K) i).prod) *
        (reject (F (previous (atSlot ha (i+1)))) u * front F K (atSlot ha (i+1)))) := by
  let j := atSlot ha i
  let k := atSlot ha (i+1)
  have ht : (F (previous k)).multiplier * (1-u.multiplier) * X k =
      reject (F (previous k)) u * front F K k := by
    rw [←reject,commute_reject,hx k,mul_assoc,←mul_assoc (F _).multiplier,hp,mul_assoc]
  have h₁ : X j * v.multiplier =
      P (previous j) * (K j * v.multiplier) * (F j).multiplier := by
    rw [hx,front,mul_assoc,mul_assoc,commute_filters,mul_assoc,mul_assoc]
  rw [h₁,mul_assoc _ (F j).multiplier,relay ha F P K X hp hx]
  rw [←ht]
  simp only [j,k,mul_assoc]

variable {m : ℕ}

def PacketSides (ha : s.card = m+4) (F : Fin (n+1) → FilterMask)
    (K : Fin (n+1) → Op) (V : Fin (m+4) → FilterMask) (h q M : ℝ) :=
  ∀ i : Fin (m+4),
    let j := atSlot ha i
    let k := atSlot ha (i+1)
    Coherent.Overlap h q M (K j * reject (F j) (V i))
      ((follow ha (front F K) i).prod * front F K k) ∧
    Coherent.Overlap h q M (K j * (V i).multiplier * (follow ha (back F K) i).prod)
      (reject (F (previous k)) (V (i+1)) * front F K k)

variable {ha' : s.card = m+4}

include hp hx in
theorem PacketSides.adjacent {V : Fin (m+4) → FilterMask} {h q M : ℝ}
    (hb : ∀ j, ‖P j‖ ≤ 1) (hh : 0 < h) (H : PacketSides ha' F K V h q M) :
    Adjacent (fun i => X (atSlot ha' i)) (fun i => (follow ha' X i).prod)
      (fun i => (V i).multiplier) (fun i => (V i).multiplier)
      ((2*π)⁻¹^2 * M * h^q) := by
  intro i
  obtain ⟨h₁,h₂⟩ := H i
  dsimp only
  rw [outside_first ha' F P K X hp hx,outside_last ha' F P K X hp hx]
  exact ⟨clip_left (hb _) (h₁.product hh),clip_left (hb _) (h₂.product hh)⟩

end Polygon.Transfer.NormalForm.Sectors.CutOrder

