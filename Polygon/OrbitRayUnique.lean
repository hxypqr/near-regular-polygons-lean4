import Polygon.Basic

/-! # Uniqueness of the reflection word of a physical leg

An open flight must lie in the interior, and each proper collision must
lie on the indicated open side. A final vertex cannot be such a collision.
-/
noncomputable section
namespace Polygon.Transfer.Ray
open Set

variable {ι : Type}

structure Table (ι : Type) (K : Body) where
  edge : ι → Set Plane
  reflect : ι → Plane → Plane
  boundary : ∀ i, edge i ⊆ frontier K.pts
  noVertex : ∀ i, Disjoint (edge i) (K.pts.extremePoints ℝ)
  unique : ∀ {i j x}, x ∈ edge i → x ∈ edge j → i = j

def line (p v : Plane) (r : ℝ) := p + r • v

structure Flight (K : Body) (p v : Plane) (t : ℝ) : Prop where
  pos : 0 < t
  inside : ∀ r ∈ Ioo (0:ℝ) t, line p v r ∈ interior K.pts
  ends : line p v t ∈ frontier K.pts

variable {K : Body} {p v : Plane} {s t : ℝ}

theorem Flight.unique (h : Flight K p v s) (k : Flight K p v t) : s = t := by
  rcases lt_trichotomy s t with ht|ht|ht
  · exact (h.ends.2 (k.inside s ⟨h.pos,ht⟩)).elim
  · exact ht
  · exact (k.ends.2 (h.inside t ⟨k.pos,ht⟩)).elim

inductive Realized (T : Table ι K) : Plane → Plane → List ι → Prop
  | stop {p v : Plane} {t : ℝ} (h : Flight K p v t) (e : line p v t ∈ K.pts.extremePoints ℝ) :
      Realized T p v []
  | step {p v : Plane} {t : ℝ} {i : ι} {w : List ι} (h : Flight K p v t) (e : line p v t ∈ T.edge i)
      (r : Realized T (line p v t) (T.reflect i v) w) : Realized T p v (i :: w)

theorem Realized.unique {T : Table ι K} {w u : List ι}
    (h : Realized T p v w) (k : Realized T p v u) : w = u := by
  induction h generalizing u with
  | stop h e =>
    cases k with
    | stop => rfl
    | step h' e' _ =>
      cases h.unique h'
      exact (Set.disjoint_left.mp (T.noVertex _) e' e).elim
  | step h e _ ih =>
    cases k with
    | stop h' e' =>
      cases h.unique h'
      exact (Set.disjoint_left.mp (T.noVertex _) e e').elim
    | step h' e' r =>
      cases h.unique h'
      cases T.unique e e'
      exact congrArg (List.cons _) (ih r)

end Polygon.Transfer.Ray
