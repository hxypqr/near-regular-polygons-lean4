import Polygon.OrbitShearOrbitAtlas

/-! # The canonical atlas is additive on every ray

Reduce one displacement to the vertical direction. Every positive scalar
multiple follows the same inverse twists and sector rotations, so the
sum can be formed at the vertical seed and carried back. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real
variable {n : ℕ} {x y a b : ℝ}

lemma Vertical.add (ha : Vertical n a) (hb : Vertical n b) : Vertical n (a+b) := by
  obtain ⟨m,rfl⟩ := ha
  obtain ⟨k,rfl⟩ := hb
  exact ⟨fun i => m i + k i,by simp [add_mul,Finset.sum_add_distrib]⟩

lemma Atlas.rotate_iff {D : Atlas n} (hr : D.Reflects) (i : ℕ) :
    D.has (rotX n i x y) (rotY n i x y) ↔ D.has x y := by
  refine ⟨?_,fun h => D.rotate h i⟩
  intro h
  have e := hr (D.rotate (hr h) i)
  convert e using 1
  · unfold rotX rotY
    linear_combination -x*sin_sq_add_cos_sq (i*(π/n))
  · unfold rotX rotY
    linear_combination -y*sin_sq_add_cos_sq (i*(π/n))

def onRay (n : ℕ) (x y t : ℝ) := Fan.Has n (t*x) (t*y)

lemma rotate_ray (hn : 5 ≤ n) (i : ℕ) (t : ℝ) :
    onRay n (rotX n i x y) (rotY n i x y) t ↔ onRay n x y t := by
  have e := Atlas.rotate_iff (x:=t*x) (y:=t*y) (canonical_reflects hn) i
  rw [show rotX n i (t*x) (t*y) = t * rotX n i x y by unfold rotX;ring,
      show rotY n i (t*x) (t*y) = t * rotY n i x y by unfold rotY;ring] at e
  exact e

lemma untwist_ray (hn : 5 ≤ n) (t : ℝ) :
    onRay n x (y-Twist.c n*x) t ↔ onRay n x y t := by
  change (canonical hn).has (t*x) _ ↔ (canonical hn).has (t*x) _
  rw [show t * (y-Twist.c n*x) = t*y-Twist.c n*(t*x) by ring]
  refine ⟨?_,fun h => (canonical hn).untwist h⟩
  intro h
  have e := Atlas.twists (canonical_reflects hn) h 1
  simpa using e

lemma vertical_ray (hn : 5 ≤ n) (hy : 0 < y) (ha : 0 < a)
    (h : Fan.Has n 0 y) (he : onRay n 0 y a) : onRay n 0 y (1+a) := by
  unfold onRay at he ⊢
  rw [mul_zero] at he
  rw [mul_zero,add_mul,one_mul]
  exact canonical_vertical hn ((h.vertical hn hy).add (he.vertical hn (mul_pos ha hy)))

theorem canonical_ray (hn : 5 ≤ n) (ha : 0 < a) (h : Fan.Has n x y)
    (he : onRay n x y a) : onRay n x y (1+a) := by
  classical
  by_cases hpos : 0 < x^2+y^2
  swap
  · have hz := le_of_not_gt hpos
    have h₁ : x = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    have h₂ : y = 0 := by nlinarith [sq_nonneg x,sq_nonneg y]
    subst x y
    simpa [onRay] using h
  obtain ⟨j,hj⟩ := rotate_sector hn hpos
  by_contra hh
  let f (p : ℝ × ℝ) := p.1^2+p.2^2
  let S := {p : ℝ × ℝ | Fan.Has n p.1 p.2 ∧ f p ≤ f (x,y) ∧ cone n p.1 p.2 ∧
    onRay n p.1 p.2 a ∧ ¬onRay n p.1 p.2 (1+a)}
  have hs : S.Finite := (Fan.bounded hn (f (x,y))).subset fun _ hp => ⟨hp.1,hp.2.1⟩
  have hne : hs.toFinset.Nonempty := by
    refine ⟨(rotX n j x y,rotY n j x y),hs.mem_toFinset.mpr
      ⟨h.rotate hn j,(rotation_norm n j x y).le,hj,(rotate_ray hn j a).mpr he,?_⟩⟩
    exact fun e => hh ((rotate_ray hn j (1+a)).mp e)
  obtain ⟨⟨u,v⟩,hu,hmin⟩ := Finset.exists_min_image _ f hne
  rw [hs.mem_toFinset] at hu
  change Fan.Has n u v ∧ u^2+v^2 ≤ f (x,y) ∧ cone n u v ∧
    onRay n u v a ∧ ¬onRay n u v (1+a) at hu
  obtain ⟨hd,hb,hc,he',ne⟩ := hu
  rcases hc.1.eq_or_lt with hz|hu
  · subst u
    have hv : 0 < v := pos_of_mul_pos_right (by simpa using hc.2)
      (Unfolding.sin_pos (n := n) (by omega)).le
    exact ne (vertical_ray hn hv ha hd he')
  obtain ⟨i,_,hcone⟩ := sector hn hc
  have ht := shorter hn hc hu i
  refine ht.not_ge (hmin (_,_) (hs.mem_toFinset.mpr
    ⟨(hd.untwist hn).rotate hn i,ht.le.trans hb,hcone,?_,?_⟩))
  · exact (rotate_ray hn i a).mpr ((untwist_ray hn a).mpr he')
  · exact fun e => ne ((untwist_ray hn _).mp ((rotate_ray hn i _).mp e))

end Polygon.Transfer.Shear.Axis

