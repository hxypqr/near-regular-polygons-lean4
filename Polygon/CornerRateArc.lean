import Polygon.CornerRateOrder

/-! Adjacent supports determine the entire face interval even for
unequal gaps. A point on the next support line witnesses all the
inequalities in the corresponding half-circle. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real Tangential

variable {m : ℕ} {θ δ : Fin m → ℝ} {H : Set Plane}

def fanOuter (θ : Fin m → ℝ) (H : Set Plane) :=
  {x | ∀ i, face (θ i) x ≤ support H (θ i)}

namespace Cyclic

variable (F : Cyclic θ δ)

private lemma comparison {α β a b c d : ℝ} (hα : α ∈ Ioo 0 π)
    (hβ : β ∈ Icc α π) (hac : c ≤ a)
    (h : b*sin α + a*cos α ≤ d*sin α + c*cos α) :
    b*sin β + a*cos β ≤ d*sin β + c*cos β := by
  have hs := sin_pos_of_pos_of_lt_pi hα.1 hα.2
  have hh := sin_nonneg_of_nonneg_of_le_pi (hα.1.le.trans hβ.1) hβ.2
  have hd := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hβ.1)
    ((sub_le_self _ hα.1.le).trans hβ.2)
  have hi := mul_nonneg (sub_nonneg.mpr hac) hd
  rw [sin_sub] at hi
  apply le_of_mul_le_mul_right _ hs
  linarith only [hi,mul_le_mul_of_nonneg_right h hh]

def left (H : Set Plane) (i : Fin m) :=
  edgeOffset (support H) (θ i) (θ i-δ (F.next.symm i)) (δ (F.next.symm i))

def right (θ δ : Fin m → ℝ) (H : Set Plane) (i : Fin m) :=
  edgeOffset (support H) (θ i) (θ i+δ i) (δ i)

lemma length_nonneg (hc : IsCompact H) (hne : H.Nonempty) (i : Fin m) :
    0 ≤ F.left H i + right θ δ H i := by
  rw [add_comm]
  exact width_nonneg hc hne (F.gap (F.next.symm i)) (F.gap i) _

lemma face_bounds (hc : IsCompact H) (hne : H.Nonempty) (i : Fin m) (x : Plane)
    (hx : face (θ i) x = support H (θ i)) :
    x ∈ fanOuter θ H ↔ tangent (θ i) x ∈ Icc (-F.left H i) (right θ δ H i) := by
  have hs (j : Fin m) := sin_pos_of_pos_of_lt_pi (F.gap j).1 (F.gap j).2
  have hr : tangent (θ i) x ≤ right θ δ H i ↔
      face (θ i + δ i) x ≤ support H (θ i + δ i) := by
    rw [right,edgeOffset,le_div_iff₀ (hs i),turn_right,hx]
    constructor <;> intro h <;> linarith
  have hl : -F.left H i ≤ tangent (θ i) x ↔
      face (θ i - δ (F.next.symm i)) x ≤ support H (θ i - δ (F.next.symm i)) := by
    rw [left,edgeOffset,neg_le,le_div_iff₀ (hs _),turn_left,hx]
    constructor <;> intro h <;> linarith
  rw [mem_Icc,hr,hl]
  constructor
  · intro h
    rw [F.ahead H,F.behind H,F.forward,F.backward]
    exact ⟨h _,h _⟩
  rintro ⟨h₁,h₂⟩ j
  by_cases hij : i = j
  · subst j; exact hx.le
  obtain ⟨β,hβ,hj⟩ := F.between i j hij
  have hi := (support_max hc hne (θ i)).choose_spec.2.2
  have hk := (support_max hc hne (θ j)).choose_spec.2.2
  have he : face (θ i+β) = face (θ j) := by
    rcases hj with hh|hh
    · rw [hh]
    rw [hh,face_periodic]
  rcases le_total β π with hb|hb
  · obtain ⟨y,hy,ey,_⟩ := support_max hc hne (θ i+δ i)
    refine le_trans ?_ (hk _ hy)
    rw [← he,turn_right,turn_right]
    rw [← ey,turn_right,turn_right] at h₂
    exact comparison (F.gap i) ⟨hβ.1,hb⟩ ((hi y hy).trans_eq hx.symm) h₂
  obtain ⟨y,hy,ey,_⟩ := support_max hc hne (θ i-δ (F.next.symm i))
  refine le_trans ?_ (hk _ hy)
  have he' : face (θ i-(2*π-β)) = face (θ j) := by
    rw [show θ i-(2*π-β) = θ i+β-2*π by ring,face_sub_periodic,he]
  rw [← he',turn_left,turn_left]
  rw [← ey,turn_left,turn_left] at h₁
  exact comparison (F.gap _) ⟨by linarith only [hβ.2],by linarith only [hb]⟩
    ((hi y hy).trans_eq hx.symm) h₁

end Cyclic
end Polygon.CornerRate
