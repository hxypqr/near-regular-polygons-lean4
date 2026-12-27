import Polygon.OrbitShearRecutPass

/-! # Arbitrarily many transverse collisions inside one strip -/
noncomputable section
namespace Polygon.Transfer.Shear.Billiard
open OrbitMark Transfer.Ray
variable {n : ℕ} [NeZero n] {K : Body} {p v : Plane} {t s : ℝ}
    {R : Plane → Plane → Prop}

inductive Bounces (n : ℕ) [NeZero n] (K : Body) (R : Plane → Plane → Prop) :
    Plane → Plane → ℝ → Prop
  | last {p v : Plane} {t : ℝ} (h : Run n K p v t R) : Bounces n K R p v t
  | next {p v : Plane} {t : ℝ} {i : Fin n} {r : ℝ}
      (h : Run n K p v r (fun q _ => q ∈ edge 0 i))
      (tail : Bounces n K R (line p v r) (reflect 0 i v) (t-r)) :
      Bounces n K R p v t

theorem Bounces.prepend (H : Arena (0 : space n) K) (h : Bounces n K (Exit n K R) p v t)
    (k : ∀ q w, R q w → ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) q w s l) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) p v (t+s) l := by
  induction h with
  | last h => exact h.prepend H k
  | @next p v t i r h _ ih =>
    apply h.hit H
    rw [show t+s-r = t-r+s by ring]
    exact ih

theorem Bounces.finish (H : Arena (0 : space n) K) (h : Bounces n K (Terminal n) p v t) :
    ∃ (j : Fin n) (l : List (Fin n)), Trip 0 K (point j 0) p v t l := by
  induction h with
  | last h => exact h.finish H
  | next h _ ih => exact h.hit H ih

end Polygon.Transfer.Shear.Billiard
