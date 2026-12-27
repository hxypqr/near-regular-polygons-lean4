import Mathlib

/-! # Adjoining i and clearing allowed denominators

A specialization is represented by its graph inside the product
of the two target rings. Trivial kernel of the first projection
ensures that the specialization respects every relation. -/
noncomputable section
namespace Polygon
namespace Hexagon.Special
abbrev F := ZMod 10009

variable (S : Subring (ℝ × F)) (u : F)

def pack (x y : ℝ × F) : ℂ × F := (x.1 + Complex.I * y.1,x.2 + u * y.2)

theorem pack_mul (hu : u^2 = -1) (x y z w : ℝ × F) :
    pack u x y * pack u z w = pack u (x*z-y*w) (x*w+y*z) := by
  apply Prod.ext
  · simp only [pack,Prod.fst_mul,Prod.fst_sub,Prod.fst_add,
      Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul]
    have h : Complex.I^2 = -1 := Complex.I_sq
    linear_combination (y.1:ℂ) * (w.1:ℂ) * h
  · simp only [pack,Prod.snd_mul,Prod.snd_sub,Prod.snd_add]
    linear_combination y.2 * w.2 * hu

def complexOrder (hu : u^2 = -1) : Subring (ℂ × F) where
  carrier := {q | ∃ x ∈ S, ∃ y ∈ S, q = pack u x y}
  zero_mem' := ⟨0,S.zero_mem,0,S.zero_mem,by simp [pack]; rfl⟩
  one_mem' := ⟨1,S.one_mem,0,S.zero_mem,by simp [pack]; rfl⟩
  neg_mem' := by
    rintro _ ⟨x,hx,y,hy,rfl⟩
    refine ⟨-x,S.neg_mem hx,-y,S.neg_mem hy,?_⟩
    apply Prod.ext <;> simp [pack] <;> ring
  add_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨z,hz,w,hw,rfl⟩
    refine ⟨x+z,S.add_mem hx hz,y+w,S.add_mem hy hw,?_⟩
    apply Prod.ext <;> simp [pack] <;> ring
  mul_mem' := by
    rintro _ _ ⟨x,hx,y,hy,rfl⟩ ⟨z,hz,w,hw,rfl⟩
    exact ⟨_,S.sub_mem (S.mul_mem hx hz) (S.mul_mem hy hw),
      _,S.add_mem (S.mul_mem hx hw) (S.mul_mem hy hz),pack_mul u hu x y z w⟩

theorem complex_zero (hu : u^2 = -1) (hs : ∀ x ∈ S, x.1 = 0 → x.2 = 0) :
    ∀ q ∈ complexOrder S u hu, q.1 = 0 → q.2 = 0 := by
  rintro _ ⟨x,hx,y,hy,rfl⟩ h
  have hr : x.1 = 0 := by simpa [pack] using congrArg Complex.re h
  have hi : y.1 = 0 := by simpa [pack] using congrArg Complex.im h
  simp [pack,hs x hx hr,hs y hy hi]

variable (T : Subring (ℂ × F))

def clear : Subring (ℂ × F) where
  carrier := {q | ∃ d : ℕ, IsUnit (d:F) ∧ (d:ℂ × F) * q ∈ T}
  zero_mem' := ⟨1,by simp,by simp⟩
  one_mem' := ⟨1,by simp,by simp⟩
  neg_mem' := by
    rintro x ⟨d,hd,hx⟩
    exact ⟨d,hd,by rw [mul_neg]; exact T.neg_mem hx⟩
  add_mem' := by
    rintro x y ⟨d,hd,hx⟩ ⟨e,he,hy⟩
    refine ⟨d*e,by rw [Nat.cast_mul]; exact hd.mul he,?_⟩
    have cast (k : ℕ) : (k : ℂ × F) ∈ T := by
      induction k with
      | zero => rw [Nat.cast_zero]; exact T.zero_mem
      | succ k ih => rw [Nat.cast_succ]; exact T.add_mem ih T.one_mem
    rw [Nat.cast_mul, mul_add,mul_assoc _ _ y,mul_comm (d:ℂ × F) e,mul_assoc]
    exact T.add_mem (T.mul_mem (cast e) hx) (T.mul_mem (cast d) hy)
  mul_mem' := by
    rintro x y ⟨d,hd,hx⟩ ⟨e,he,hy⟩
    refine ⟨d*e,by rw [Nat.cast_mul]; exact hd.mul he,?_⟩
    rw [Nat.cast_mul,mul_mul_mul_comm]
    exact T.mul_mem hx hy

theorem clear_zero (hs : ∀ q ∈ T, q.1 = 0 → q.2 = 0) :
    ∀ q ∈ clear T, q.1 = 0 → q.2 = 0 := by
  rintro q ⟨d,hd,hq⟩ hz
  have he := hs _ hq (by simp [hz])
  apply hd.mul_right_cancel
  simpa [mul_comm] using he

def first : clear T →+* ℂ := (RingHom.fst ℂ F).comp (clear T).subtype
def second : clear T →+* F := (RingHom.snd ℂ F).comp (clear T).subtype

theorem injective (hs : ∀ q ∈ T, q.1 = 0 → q.2 = 0) : Function.Injective (first T) := by
  intro x y h
  apply Subtype.ext
  apply Prod.ext
  · exact h
  exact sub_eq_zero.mp (clear_zero T hs _ (clear T |>.sub_mem x.property y.property)
    (sub_eq_zero.mpr h))

end Hexagon.Special
end Polygon
