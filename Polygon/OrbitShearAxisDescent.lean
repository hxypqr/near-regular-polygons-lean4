import Polygon.OrbitShearAxisCode

/-! Euclidean descent for a locally finite collection of straight
displacements, stable under the basic rotation and inverse twist.
No reduction, normal form or length formula is assumed. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real
variable {n : ℕ}

/-- Holonomies in the union of the two pictures. Finiteness is
required only in bounded sets. The twist and rotation assumptions
are separate, since a rotation can exchange pictures. -/
structure Atlas (n : ℕ) where
  has : ℝ → ℝ → Prop
  localFinite : ∀ B : ℝ, {p : ℝ × ℝ | has p.1 p.2 ∧ p.1^2+p.2^2 ≤ B}.Finite
  rotate : ∀ {x y : ℝ}, has x y → ∀ j : ℕ, has (rotX n j x y) (rotY n j x y)
  untwist : ∀ {x y : ℝ}, has x y → has x (y-Twist.c n*x)
  vertical : ∀ {y : ℝ}, has 0 y → 0 < y → Vertical n y

theorem Atlas.encode (D : Atlas n) (hn : 5 ≤ n) {x y : ℝ} (hp : D.has x y)
    (hc : cone n x y) : Encoded n x y := by
  classical
  by_contra h
  let f (p : ℝ × ℝ) := p.1^2+p.2^2
  let S := {p : ℝ × ℝ | D.has p.1 p.2 ∧ f p ≤ f (x,y) ∧ cone n p.1 p.2 ∧
    ¬ Encoded n p.1 p.2}
  have hs : Set.Finite S := (D.localFinite (f (x,y))).subset fun _ hh => ⟨hh.1, hh.2.1⟩
  have hne : hs.toFinset.Nonempty := ⟨(x,y),hs.mem_toFinset.mpr ⟨hp,le_rfl,hc,h⟩⟩
  obtain ⟨⟨u,v⟩,hu,hmin⟩ := Finset.exists_min_image _ f hne
  rw [hs.mem_toFinset] at hu
  change D.has u v ∧ u^2+v^2 ≤ f (x,y) ∧ cone n u v ∧ ¬ Encoded n u v at hu
  obtain ⟨hd,hb,hc',he⟩ := hu
  rcases hc'.1.eq_or_lt with hz | hpos
  · subst u
    have hv : 0 < v := pos_of_mul_pos_right (by simpa using hc'.2)
      (Unfolding.sin_pos (n := n) (by omega)).le
    exact he (terminal hn (D.vertical hd hv))
  obtain ⟨j,hj,hcone⟩ := sector hn hc'
  have ht := shorter hn hc' hpos j
  have hh := D.rotate (D.untwist hd) j
  exact ht.not_ge (hmin (_,_) (hs.mem_toFinset.mpr ⟨hh,ht.le.trans hb,hcone,fun hg => he (reverse_step hn hj hg)⟩))

lemma rotation_norm (n j : ℕ) (x y : ℝ) :
    (rotX n j x y)^2 + (rotY n j x y)^2 = x^2 + y^2 := by
  unfold rotX rotY
  linear_combination (x^2+y^2) * sin_sq_add_cos_sq (j*(π/n))

lemma rotate_n (hn : 5 ≤ n) (x y : ℝ) : rotX n n x y = -x := by
  simp [rotX,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

lemma rotate_sector (hn : 5 ≤ n) {x y : ℝ} (h : 0 < x^2+y^2) :
    ∃ j : ℕ, cone n (rotX n j x y) (rotY n j x y) := by
  have ha : ∃ i : ℕ, 0 ≤ rotX n i x y := by
    rcases le_total 0 x with hx|hx
    · exact ⟨0, by simp [rotX,hx]⟩
    · exact ⟨n, by rw [rotate_n hn]; linarith⟩
  obtain ⟨i,hi⟩ := ha
  by_contra! hh
  have hall (k : ℕ) : 0 ≤ rotX n (i+k) x y := by
    induction k with
    | zero => exact hi
    | succ k ih =>
      rw [← Nat.add_assoc,ray_succ]
      exact sub_nonneg.mpr (le_of_not_gt (fun he => hh _ ⟨ih,he⟩))
  have hneg (k : ℕ) : rotX n (i+k+n) x y = -rotX n (i+k) x y := by
    rw [rotX,Nat.cast_add,add_mul,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),
      cos_add_pi,sin_add_pi,rotX]
    ring
  have hz (k : ℕ) : rotX n (i+k) x y = 0 := by
    have h₁ := hall (k+n)
    rw [← Nat.add_assoc,hneg] at h₁
    exact le_antisymm (neg_nonneg.mp h₁) (hall k)
  have hx : rotX n i x y = 0 := hz 0
  have hy := hz (0+1)
  rw [← Nat.add_assoc,ray_succ,hx,mul_zero,zero_sub,neg_eq_zero] at hy
  have hy' := (mul_eq_zero.mp hy).resolve_left (Unfolding.sin_pos (by omega)).ne'
  rw [← rotation_norm n i,hx,hy'] at h
  norm_num at h

end Polygon.Transfer.Shear.Axis
