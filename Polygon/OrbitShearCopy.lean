import Polygon.OrbitShearRays

/-! Relabelling a reflection word by an actual dihedral symmetry.
An orientation-reversing element sends edge i to the forward edge
starting at the image of its terminal vertex. -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark DihedralGroup
variable {n : ℕ} [NeZero n]

def mirrorFlag : DihedralGroup n → Bool
  | r _ => false
  | sr _ => true

def edge (g : DihedralGroup n) (i : Fin n) :=
  if mirrorFlag g then perm g (i+1) else perm g i

lemma edge_vertices (g : DihedralGroup n) (i : Fin n) :
    (edge g i = perm g i ∧ edge g i+1 = perm g (i+1)) ∨
    (edge g i = perm g (i+1) ∧ edge g i+1 = perm g i) := by
  cases g with
  | r k => left; simp [edge,mirrorFlag,perm,add_assoc]
  | sr k => right; simp [edge,mirrorFlag,perm];abel

lemma change_origin {v u z : Plane} (hu : ‖u‖ = 1) :
    v + (2 * inner ℝ u (z-v)) • u - (z-v) =
    v+u + (2 * inner ℝ (-u) (z-(v+u))) • (-u) - (z-(v+u)) := by
  rw [inner_neg_left,inner_sub_right,inner_sub_right,inner_add_right,real_inner_self_eq_norm_sq,
    hu]
  module

lemma reflect_equivariant (hn : 5 ≤ n) (g : DihedralGroup n) (i : Fin n) (z : Plane) :
    reflectSide (edge g i) 0 (ortho g z) = ortho g (reflectSide i 0 z) := by
  have hm : 3 ≤ n := by omega
  rw [mirror hm,mirror hm,point_zero,point_zero,map_sub,map_add,map_smul,
    map_sub,← (ortho g).inner_map_map (side i) (z - vertex n i),ortho_vertex,map_sub,ortho_vertex]
  rcases edge_vertices g i with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · have hs : ortho g (side i) = side (edge g i) := by
      rw [side,side,map_sub,ortho_vertex,ortho_vertex,h₂,h₁]
    rw [hs,h₁]
  have hs : ortho g (side i) = -side (edge g i) := by
    rw [side,side,map_sub,ortho_vertex,ortho_vertex,h₂,h₁,neg_sub]
  have h₃ : vertex n (perm g i) = vertex n (edge g i) + side (edge g i) := by
    rw [side,h₂]
    abel
  rw [hs,h₃]
  exact change_origin (side_unit hm _)

lemma unfold_copy (hn : 5 ≤ n) (g : DihedralGroup n) (i : Fin n) (w : List (Fin n)) :
    unfolded (perm g i) (w.map (edge g)) 0 = ortho g (unfolded i w 0) := by
  induction w with
  | nil => simp only [List.map_nil,unfolded,point_zero,ortho_vertex]
  | cons j w ih =>
    simp only [List.map_cons,unfolded,ih,reflect_equivariant hn]

structure Copy (p q : Leg n) (g : DihedralGroup n) (rev : Bool) : Prop where
  start : q.start = perm g (if rev then p.finish else p.start)
  finish : q.finish = perm g (if rev then p.start else p.finish)
  word : q.word = (if rev then p.word.reverse else p.word).map (edge g)

variable {p q : Leg n} {g : DihedralGroup n} {rev : Bool}

lemma Copy.hits (h : Copy p q g rev) : q.word.length = p.word.length := by
  rw [h.word,List.length_map]
  split <;> simp

lemma Copy.rays (hn : 5 ≤ n) (h : Copy p q g rev) :
    outgoing q = ortho g (if rev then incoming p else outgoing p) ∧
    incoming q = ortho g (if rev then outgoing p else incoming p) := by
  cases rev <;>
    simp only [outgoing,incoming,h.start,h.finish,h.word,if_true,Bool.false_eq_true,if_false,
      ← List.map_reverse,List.reverse_reverse,unfold_copy hn,point_zero,map_sub,ortho_vertex,
      and_self]

lemma Copy.length (hn : 5 ≤ n) (h : Copy p q g rev) : q.length 0 = p.length 0 := by
  change ‖outgoing q‖ = p.length 0
  rw [(h.rays hn).1,LinearIsometryEquiv.norm_map]
  split
  · exact incoming_norm (by omega) p
  rfl

end Polygon.Transfer.Shear
