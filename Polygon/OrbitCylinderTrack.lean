import Polygon.OrbitCylinderRoll

/-! # A fixed list of physical walls for a whole period of the lifted strip -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray Core
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F G : Room}
    {s u v x y : ℝ} {i k l : Fin n} {p q : Plane}

inductive Track (n j : ℕ) [NeZero n] (s : ℝ) :
    Bool → Room → List (Fin n) → Bool → Room → Prop where
  | nil (a : Bool) (F : Room) : Track n j s a F [] a F
  | cons {a : Bool} {F : Room} {i : Fin n} {w : List (Fin n)} {b : Bool} {G : Room} (h : Panel j a F s i)
      (t : Track n j s (!a) (F.neighbor (width n j) i) w b G) :
      Track n j s a F (i::w) b G

lemma loop_track (hi : Panel j a F s i) (hk : Panel j a F (-s) k)
    (l : Fin n) (m : ℕ) :
    Track n j s a (roll F l) (Core.loop i k l m) a (roll F (l + m • Core.step i k)) := by
  induction m generalizing l with
  | zero => simp only [Core.loop,zero_smul,add_zero];exact .nil _ _
  | succ m ih =>
    rw [Core.loop]
    refine .cons (hi.rotate l) ?_
    have h := (hk.rotate l).other (l+i)
    rw [show l+i+(l+i)-(l+k)=l+i+i-k by abel] at h
    refine .cons h ?_
    rw [Bool.not_not,show l+i+i-k = l+i+(l+i)-(l+k) by abel,pair_room,
      show Core.step (l+i) (l+k) = Core.step i k by unfold Core.step;abel,
      roll_add,succ_nsmul,show l+(m • Core.step i k+Core.step i k) =
        l+Core.step i k+m • Core.step i k by abel]
    exact ih _

omit [NeZero n] in
lemma loop_size (i k l : Fin n) (m : ℕ) : (Core.loop i k l m).length = 2*m := by
  induction m generalizing l with
  | zero => rfl
  | succ m ih =>
    simp only [Core.loop,List.length_cons,ih]
    omega

theorem track_period (hi : Panel j a F s i) (hk : Panel j a F (-s) k) :
    Track n j s a F (Core.loop i k 0 n) a F := by
  have hz : n • Core.step i k = 0 := by
    apply (ZMod.finEquiv n).injective
    rw [map_nsmul,map_zero,nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  simpa only [hz,zero_add,roll_zero] using loop_track hi hk 0 n

lemma Track.append {c : Bool} {J : Room} {w z : List (Fin n)}
    (h : Track n j s a F w b G) (g : Track n j s b G z c J) :
    Track n j s a F (w ++ z) c J := by
  induction h with
  | nil => exact g
  | cons hp _ ih => exact .cons hp (ih g)

end Polygon.Transfer.Shear.Axis.Strips.Wrap
