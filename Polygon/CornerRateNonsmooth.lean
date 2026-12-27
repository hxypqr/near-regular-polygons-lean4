import Polygon.CornerRateAreaLaw

/-! A planar convex figure has only countably many points with two
independent supporting normals. Each such point has a disjoint open
set of exposing linear functionals. -/

noncomputable section
namespace Polygon.CornerRate
open Set Real MeasureTheory Filter Topology Tangential Erosion Metric

def nonsmooth (X : Set Plane) := {x ∈ X | ∃ a b : ℝ, 0 < sin (b-a) ∧
  face a x = support X a ∧ face b x = support X b}

def exposing (X : Set Plane) (x : Plane) := interior {v : ℝ × ℝ | ∀ y ∈ X, y ≠ x →
  v.1 * y 0 + v.2 * y 1 < v.1 * x 0 + v.2 * x 1}

variable {X : Set Plane} {a b : ℝ} {x : Plane}

lemma exposing_nonempty (hX : Figure X) (hx : x ∈ nonsmooth X) : (exposing X x).Nonempty := by
  obtain ⟨_,a,b,h,h₁,h₂⟩ := hx
  let A (v : ℝ × ℝ) := v.1 * sin b - v.2 * cos b
  let B (v : ℝ × ℝ) := v.2 * cos a - v.1 * sin a
  let U := {v | 0 < A v} ∩ {v | 0 < B v}
  have hu : IsOpen U :=
    (isOpen_lt continuous_const (by unfold A; fun_prop)).inter
      (isOpen_lt continuous_const (by unfold B; fun_prop))
  have hv : (cos a + cos b, sin a + sin b) ∈ U := by
    rw [sin_sub] at h
    constructor <;> dsimp [A,B] <;> nlinarith only [h]
  refine ⟨_,interior_maximal ?_ hu hv⟩
  intro v hV y hy hne
  have ha := (hX.bound a y hy).trans_eq h₁.symm
  have hb := (hX.bound b y hy).trans_eq h₂.symm
  have hi : A v * face a y + B v * face b y < A v * face a x + B v * face b x := by
    rcases ha.eq_or_lt with he|he
    · have hb' : face b y < face b x := hb.lt_of_ne (fun e => hne (pair_injective h he e))
      exact add_lt_add_of_le_of_lt (by rw [he]) (mul_lt_mul_of_pos_left hb' hV.2)
    exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left he hV.1)
      (mul_le_mul_of_nonneg_left hb hV.2.le)
  have hl (z : Plane) : A v * face a z + B v * face b z =
      sin (b-a) * (v.1*z 0 + v.2*z 1) := by
    simp only [A,B,face,LinearMap.coe_mk,AddHom.coe_mk,sin_sub]
    ring
  rw [hl,hl] at hi
  exact lt_of_mul_lt_mul_left hi h.le

lemma countable_nonsmooth (hX : Figure X) : (nonsmooth X).Countable := by
  have hd : (nonsmooth X).PairwiseDisjoint (exposing X) := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro v hv hv'
    have h := (interior_subset (show v ∈ exposing X x from hv)) y hy.1 (Ne.symm hne)
    exact h.not_ge ((interior_subset (show v ∈ exposing X y from hv')) x hx.1 hne).le
  exact hd.countable_of_isOpen (fun _ _ => isOpen_interior) (fun _ h => exposing_nonempty hX h)

lemma aligned (h : sin (b-a) = 0) : face b = face a ∨ face b = -face a := by
  have hh := sin_sq_add_cos_sq (b-a)
  rw [h] at hh
  have he (z : Plane) : face b z = face a z * cos (b-a) := by
    have h' := turn_right a (b-a) z
    rw [add_sub_cancel,h,mul_zero,zero_add] at h'
    exact h'
  have h' : cos (b-a) = 1 ∨ cos (b-a) = -1 := by
    rcases le_total 0 (cos (b-a)) with hc|hc
    · left; nlinarith
    · right; nlinarith
  rcases h' with h'|h'
  · left; exact LinearMap.ext fun z => by rw [he,h',mul_one]
  right; exact LinearMap.ext fun z => by rw [he,h',mul_neg_one,LinearMap.neg_apply]

lemma normal_of_smooth (hx : x ∈ X) (ha : face a x = support X a)
    (hh : x ∉ nonsmooth X) : RegularNormal X a := by
  refine ⟨x,hx,ha,fun b hb => aligned ?_⟩
  rcases lt_trichotomy (sin (b-a)) 0 with h|h|h
  · exact (hh ⟨hx,b,a,by rw [← neg_sub b a,sin_neg];exact neg_pos.mpr h,hb,ha⟩).elim
  · exact h
  exact (hh ⟨hx,a,b,h,ha,hb⟩).elim

end Polygon.CornerRate
