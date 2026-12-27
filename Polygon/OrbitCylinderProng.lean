import Polygon.OrbitCylinderBaseRay
import Polygon.OrbitCylinderFold

/-! # Recovery of an actual reflection list from a prong on the double -/
noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Axis Billiard
variable {n : ℕ} [NeZero n] {A : Piece n → Prop} {K : Body}

/-- The initial short ray is specified on the double. Allow the opposite
orientation of the frame and an arbitrary crossing of a tile boundary. -/
def Label.FromShort (L : Label n A) (K : Body) (a : ℕ) (M : Leg n) :=
  ∃ u, BaseRay n K L.chord u ∧
    (SameProng (wedge n) (bearing M) (u + L.angleAt a) ∨
     SameProng (wedge n) (bearing M) (u - L.angleAt a))

theorem Label.FromShort.to_base {L : Label n A} (hn : 5 ≤ n) (hK : Regular n K)
    {a : ℕ} (ha : 0 < a) {M : Leg n} (hm : Trajectory K M 0)
    (h : L.FromShort K a M) :
    ∃ θ, BaseRay n K L.chord θ ∧ |bearing M - θ| = -L.angleAt a := by
  obtain ⟨u,hu,hf⟩ := h
  have hw := bearing_upper hn hK hm
  have he : bearing M ∈ Set.Icc (0:ℝ) (wedge n) := by
    rw [wedge,mul_div_assoc]
    exact ⟨InnerProductGeometry.angle_nonneg _ _,by linarith⟩
  refine ⟨u,hu,SameProng.distance hn he (shiftAngle_range hn ha L.positive L.chord) ?_ hf⟩
  have hh := hu.options hn hK
  cases hc : L.chord <;> simp [hc,initial,Twist.angle] at hh <;> tauto

theorem Label.FromShort.copy {L : Label n A} (hn : 5 ≤ n) (hK : Regular n K)
    {a : ℕ} (ha : 0 < a) (ht : Through (L.leg a) 0)
    {M : Leg n} (hm : Trajectory K M 0) (hl : M.length 0 = L.len a)
    (h : L.FromShort K a M) :
    ∃ g s, Copy (L.leg a) M g s :=
  L.copy_of_base hn hK ha ht hm hl (h.to_base hn hK ha hm)

end Polygon.Transfer.Shear

