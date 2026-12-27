import Polygon.OrbitCylinderWrapExit
import Polygon.OrbitShearReadDouble

/-! # Removing a zero-time crossing at the incoming vertex -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
open scoped Classical
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F : Room}
    {s u v x y z : ℝ} {i : Fin n} {R : Plane → Plane → Prop}

lemma advance (hn : 5 ≤ n) (hs : switch s) (hF : Has n j a F)
    (hi : F.locate 0 u = point i 0) (hu : u = s*half n j a)
    (hb : turns a (m+1) = b) (hz : z = v-u+s*(↑(m+1 : ℕ):ℝ)*pitch n j) :
    ∃ (G : Room) (k : Fin n) (w : ℝ), Has n j (!a) G ∧ FirstEdge n j a F i k s ∧
      (∀ p q, reflect 0 k (F.speed p q) = G.speed p q) ∧
      G.locate 0 w = point i 0 ∧ |w| = half n j (!a) ∧ s*w = -half n j (!a) ∧
      turns (!a) m = b ∧ z = v-w+s*m*pitch n j := by
  subst u
  obtain ⟨k,_,hq,he⟩ := (hF.rim hn hs).witness
  refine ⟨_,k,-(s*half n j (!a)),hF.neighbor k,⟨?_,?_⟩,fun p q =>
    Room.neighbor_speed hn F _ p q k,?_,?_,?_,hb,?_⟩
  · simpa [Room.wall] using hi
  · intro r hr hr'
    rw [Room.wall_endpoints]
    exact he r hr hr'
  · rw [Room.neighbor_locate,sub_zero,neg_neg,hq,hi]
  · rw [abs_neg,abs_mul,hs.abs,one_mul,abs_of_nonneg (half_ge_zero hn hF.1 _)]
  · rcases hs with rfl|rfl <;> ring
  · rw [hz,Nat.cast_succ,pitch,← half_sum n j a]
    ring

end Polygon.Transfer.Shear.Axis.Strips.Wrap
