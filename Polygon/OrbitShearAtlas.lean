import Polygon.OrbitShearAxisDescent

/-! Reduction of physical isolation to a discrete translation atlas
and identification of a rotated displacement, up to the two signs. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
variable {n : ℕ} {U : Target n}

def congruent (U : Target n) (x y : ℝ) (k : ℕ) :=
  ∃ j : ℕ, |rotX n j x y| = |U.x| ∧ |rotY n j x y| = |U.vert k|

lemma standard_congruent (w : Compression.Chain n) {x y : ℝ} {j k : ℕ}
    (hx : rotX n j x y = sin (π/n)*v w 1)
    (hy : rotY n j x y = v w 0+cos (π/n)*v w 1)
    (h : standard U (v w) k) : congruent U x y k := by
  obtain ⟨r,hr,hr'⟩ := h
  fin_cases r
  · refine ⟨j,?_⟩
    rw [hx,hy]
    exact ⟨hr,hr'⟩
  · change |sin (π/n)*v w 0| = |U.x| at hr
    change |v w 1+cos (π/n)*v w 0| = |U.vert k| at hr'
    have hx' : rotX n (j+1) x y = -(sin (π/n)*v w 0) := by
      rw [ray_succ,hx,hy]
      ring
    have hy' : rotY n (j+1) x y = v w 1+cos (π/n)*v w 0 := by
      have hstep : rotY n (j+1) x y =
          sin (π/n)*rotX n j x y + cos (π/n)*rotY n j x y := by
        unfold rotY rotX
        rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,sin_add,cos_add]
        ring
      rw [hstep,hx,hy]
      linear_combination v w 1 * sin_sq_add_cos_sq (π/n)
    exact ⟨j+1,by rw [hx',abs_neg,hr],by rw [hy',hr']⟩

variable [NeZero n] {A : Piece n → Prop} {copy : ℕ → Leg n → Prop}

/-- A physical chain may be represented in either of the two pictures.
Only a geometric comparison of its holonomy to the target is needed. -/
def Readout (D : Atlas n) (U : Target n) (A : Piece n → Prop)
    (copy : ℕ → Leg n → Prop) : Prop :=
  ∀ p, A p → ∃ x y, D.has x y ∧ x^2+y^2 = p.len^2 ∧
    ∀ k : ℕ, congruent U x y k → SingleCopy (copy k) p

theorem Atlas.descent (D : Atlas n) (hn : 5 ≤ n)
    (h : Readout D U A copy) : Descent U A copy := by
  intro p hp
  obtain ⟨x,y,hd,he,hc⟩ := h p hp
  have hpos : 0 < x^2+y^2 := by rw [he]; exact pow_pos (p.root hn).1 2
  obtain ⟨j,hj⟩ := rotate_sector hn hpos
  obtain ⟨w,hx,hy⟩ := D.encode hn (D.rotate hd j) hj
  exact ⟨w, (length_identity hn w hx hy).trans ((rotation_norm _ _ _ _).trans he),
    fun k hk => hc k (standard_congruent w hx hy hk)⟩

theorem Atlas.frames (D : Atlas n) (hn : 5 ≤ n) (hne : n ≠ 6)
    (hu : U.c = Twist.c n) (h : Readout D U A copy) : Frames U A copy :=
  Axis.frames hn hne hu (D.descent hn h)

end Polygon.Transfer.Shear.Axis
