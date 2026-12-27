import Polygon.OrbitCylinderTemplates

/-! # The dihedral and reversal stabilizer of a marked leg -/
noncomputable section
namespace Polygon.Transfer.Shear.Mark
open OrbitMark
open scoped Classical Fin.CommRing
variable {n r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}

structure Motion (n : ℕ) where
  g : DihedralGroup n
  rev : Bool

omit [NeZero n] in
lemma motion_ext {p q : Motion n} (hg : p.g = q.g) (hr : p.rev = q.rev) : p = q := by
  cases p; cases q; congr

instance : Fintype (Motion n) :=
  Fintype.ofEquiv (DihedralGroup n × Bool)
    ⟨fun x => ⟨x.1,x.2⟩,fun x => (x.g,x.rev),fun _ => rfl, fun _ => rfl⟩

instance : Group (Motion n) where
  mul a b := ⟨a.g*b.g,a.rev ^^ b.rev⟩
  one := ⟨1,false⟩
  inv a := ⟨a.g⁻¹,a.rev⟩
  mul_assoc a b c := motion_ext (mul_assoc _ _ _) (Bool.xor_assoc _ _ _)
  one_mul a := motion_ext (one_mul _) (by change (false ^^ a.rev) = a.rev; simp)
  mul_one a := motion_ext (mul_one _) (by change (a.rev ^^ false) = a.rev; simp)
  inv_mul_cancel a := motion_ext (inv_mul_cancel _) (Bool.xor_self _)

lemma edge_mul (g h : DihedralGroup n) (i : Fin n) :
    edge (g*h) i = edge g (edge h i) := by
  cases g <;> cases h <;> simp [edge,mirrorFlag,perm,posIdx] <;> abel

lemma edge_one : edge (1 : DihedralGroup n) = id := by
  funext i
  rw [edge,show mirrorFlag (1:DihedralGroup n) = false from rfl]
  simp only [Bool.false_eq_true,if_false,perm_one,id_eq]

def act (hn : 5 ≤ n) (p : Motion n) (L : Leg n) := instanceLeg hn L p.g p.rev

lemma act_one (hn : 5 ≤ n) (L : Leg n) : act hn 1 L = L := by
  change instanceLeg hn L 1 false = L
  cases L
  simp [instanceLeg,edge_one,perm_one]

lemma act_mul (hn : 5 ≤ n) (p q : Motion n) (L : Leg n) :
    act hn (p*q) L = act hn p (act hn q L) := by
  have e : edge (p.g*q.g) = edge p.g ∘ edge q.g := funext (edge_mul _ _)
  change instanceLeg hn L (p.g*q.g) (p.rev ^^ q.rev) =
    instanceLeg hn (instanceLeg hn L q.g q.rev) p.g p.rev
  cases hr : p.rev <;> cases hs : q.rev <;>
    simp [instanceLeg,List.map_map,List.map_reverse,e,perm_mul]

abbrev Stabilizer (hn : 5 ≤ n) (L : Leg n) := {p : Motion n // act hn p L = L}

def multiplicity (hn : 5 ≤ n) (S : Selection n A (Fin r)) :=
  r * ∏ t, Fintype.card (Stabilizer hn (S.leg t))

lemma multiplicity_pos (hn : 5 ≤ n) (S : Selection n A (Fin r)) :
    0 < multiplicity hn S := by
  refine Nat.mul_pos (NeZero.pos r) (Finset.prod_pos fun t _ => ?_)
  exact Fintype.card_pos_iff.mpr ⟨⟨1,act_one hn _⟩⟩

end Polygon.Transfer.Shear.Mark
