import Polygon.OrbitCylinderWrapExit

/-! # A complete strip with arbitrary slope and a strict port -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips.Wrap
open Real OrbitMark RegularTiles Billiard Transfer.Ray
open scoped Classical
variable {n j m : ℕ} [NeZero n] {a b : Bool} {K : Body} {F : Room}
    {s u v x y z : ℝ} {i : Fin n} {R : Plane → Plane → Prop}

theorem full (hn : 5 ≤ n) (H : Arena (0 : space n) K) (hs : switch s) (hx : 0 < x)
    (hF : Has n j a F) (hu : |u| ≤ half n j a) (hb : turns a m = b)
    (hv : |v| ≤ half n j (!b)) (hi : |u| < half n j a ∨ |v| < half n j (!b) ∨ m ≠ 0)
    (hp : m ≠ 0 → s*u < half n j a ∧ -s*v < half n j (!b))
    (he : y/x*width n j = v-u+s*m*pitch n j)
    (out : ∀ G, Has n j b G → R (G.locate (width n j) v) (G.speed x y)) :
    Bounces n K R (F.locate 0 u) (F.speed x y) (width n j/x) := by
  by_cases hm : m = 0
  · subst m
    rw [turns] at hb
    subst b
    simp only [Nat.cast_zero,mul_zero,zero_mul,add_zero] at he
    have ht : line (F.locate 0 u) (F.speed x y) (width n j/x) =
        F.locate (width n j) v := by
      rw [Room.travel,zero_add,div_mul_cancel₀ _ hx.ne',
        show width n j/x*y = y/x*width n j by ring,he,add_sub_cancel]
    apply Bounces.last
    rw [Run,ht]
    exact ⟨div_pos hF.positive hx,hF.left_mem hn H hu,hF.right_mem hn H hv,
      hF.across hn H hu hv (by simpa using hi),out F hF⟩
  · have h : Entry n j a s 0 u := .inl ⟨rfl,hu,(hp hm).1⟩
    simpa only [zero_mul,sub_zero,one_mul] using
      traverse hn H hs hx hF h (fun h₀ => (hm h₀).elim) hb hv (hp hm).2
        (by simpa only [sub_zero,one_mul] using he) out

end Polygon.Transfer.Shear.Axis.Strips.Wrap
