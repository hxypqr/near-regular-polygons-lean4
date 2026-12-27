import Polygon.CompressionLength

/-! # The degenerate competing quadratic

Use orthonormal coordinates with vertical axis along the image of e
under the fixed part of the competing word. If this image has squared
length S, preservation of area turns a shear with coefficient c into
one with coefficient ±cS. In these coordinates an affine identity of
squared lengths forces S to be rational, hence equal to one.
-/

noncomputable section
namespace Polygon
namespace Compression

open Real Unfolding Filter
variable {n : ℕ}

/-- Vector (x,y) before the last twist. Its horizontal component need
not belong to the real cyclotomic field. -/
structure Target (n : ℕ) where
  x : ℝ
  y : ground n
  c : ℝ
  x_ne : x ≠ 0
  c_ne : c ≠ 0
  xx : x^2 ∈ ground n
  cx : c*x ∈ ground n
  irr : Irrational (2*y.val/(c*x))

namespace Target

variable (U : Target n)

def slope : ground n := ⟨U.c*U.x,U.cx⟩
def A : ground n := U.slope^2
def D : ground n := 2*U.slope*U.y
def C : ground n := ⟨U.x^2,U.xx⟩ + U.y^2
def F (k : ℕ) := poly U.A U.D U.C k
def vert (k : ℝ) := U.y.val + k*(U.c*U.x)
def P (k : ℝ) := U.x^2 + (U.vert k)^2

theorem av : U.A.val = (U.c*U.x)^2 := map_pow (ground n).subtype _ _
theorem dv : U.D.val = 2*(U.c*U.x)*U.y.val := by
  change (ground n).subtype U.D = _
  simp only [D,map_mul,map_ofNat]
  rfl
theorem cv : U.C.val = U.x^2 + U.y.val^2 := by
  change (ground n).subtype U.C = _
  simp only [C,map_add,map_pow]
  rfl

theorem pos : 0 < U.A.val := by
  rw [U.av]; exact sq_pos_of_ne_zero (mul_ne_zero U.c_ne U.x_ne)

theorem leading : U.A ≠ 0 := fun h => U.pos.ne' (congrArg Subtype.val h)

theorem ratio : Irrational (U.D.val/U.A.val) := by
  have hx := U.x_ne
  have hc := U.c_ne
  rw [U.av,U.dv,show 2*(U.c*U.x)*U.y.val/(U.c*U.x)^2 = 2*U.y.val/(U.c*U.x)
    by field_simp]
  exact U.irr

theorem eval (k : ℝ) : U.A.val*k^2 + U.D.val*k + U.C.val = U.P k := by
  rw [U.av,U.dv,U.cv,P,vert]
  ring

theorem value (k : ℕ) : (U.F k).val = U.P k := by rw [F,poly_val,U.eval]

theorem injective : Function.Injective (fun k : ℕ => U.P (k:ℝ)) := by
  intro k l he
  change U.P (k:ℝ) = U.P (l:ℝ) at he
  obtain ⟨a,b,c,h⟩ := Twist.parameters U.pos.ne' U.ratio U.C.val 0 0 (U.P l)
  have hp (j : ℕ) (hj : U.P j = U.P l) : (j:ℚ) = c := by
    have h' := h j 0 (by simpa only [Rat.cast_natCast,Rat.cast_zero,zero_mul,zero_add,
      U.eval] using hj)
    simpa using h'
  exact_mod_cast (hp k he).trans (hp l rfl).symm

end Target

/-- With q the initial chord scale, all sufficiently large inner
exponents supply targets satisfying the arithmetic hypotheses. -/
theorem twist_targets (hn : 5 ≤ n) (hne : n ≠ 6)
    {q : ℝ} (hq : 0 < q) (hq' : q ∈ ground n) :
    ∀ᶠ b : ℕ in atTop, ∃ U : Target n, U.x = q*Twist.x n b ∧ U.y.val = q*Twist.y n b ∧
      U.c = Twist.c n := by
  filter_upwards [Twist.inner_twist hn hne] with b h
  obtain ⟨hx,hi⟩ := h
  have hc := (Twist.trig_pos hn).2.2.2
  obtain ⟨h₁,h₂,h₃⟩ := Twist.coordinates hn b
  have hm : Twist.c n*(q*Twist.x n b) ∈ ground n := by
    rw [mul_left_comm]
    exact (ground n).mul_mem hq' h₃
  have ht : (q*Twist.x n b)^2 ∈ ground n := by
    rw [mul_pow]
    exact (ground n).mul_mem ((ground n).pow_mem hq' 2) h₁
  have hir : Irrational (2*(q*Twist.y n b)/(Twist.c n*(q*Twist.x n b))) := by
    rintro ⟨r,hr⟩
    apply hi
    refine ⟨r/2,?_⟩
    push_cast
    rw [hr,Twist.slope]
    field_simp
  exact ⟨⟨q*Twist.x n b,⟨q*Twist.y n b,(ground n).mul_mem hq' h₂⟩,Twist.c n,
    (mul_pos hq hx).ne',hc.ne',ht,hm,hir⟩,rfl,rfl,rfl⟩

structure Run (n : ℕ) where
  x : ℝ
  y : ℝ
  z : ℝ
  x_ne : x ≠ 0
  z_ne : z ≠ 0
  axis : List (Block n)
  norm : (direction axis).val = |z|

namespace Run
variable (R : Run n) (U : Target n)

def v := U.c*R.x*R.z
def vert (t : ℝ) := R.y + t*(R.v U)
def P (t : ℝ) := R.x^2 + (R.vert U t)^2
def Aligned (k t : ℝ) : Prop :=
  develop R.axis 0 0 = 1 ∧ develop R.axis 1 0 = 0 ∧ |R.z| = 1 ∧
    |R.x| = |U.x| ∧ |R.vert U t| = |U.vert k|

theorem v_ne : R.v U ≠ 0 := mul_ne_zero (mul_ne_zero U.c_ne R.x_ne) R.z_ne

theorem eval (t : ℝ) :
    (R.v U)^2*t^2 + (2*(R.v U)*R.y)*t + (R.x^2+R.y^2) = R.P U t := by
  unfold P vert; ring

theorem minimum_eq {b d : ℝ} (hb : b ≠ 0)
    (h : ∀ t : ℝ, U.P (b*t+d) = R.P U t) : R.x^2 = U.x^2 := by
  have hux := U.x_ne
  have huc := U.c_ne
  have hr := h (-R.y/R.v U)
  have ht : R.vert U (-R.y/R.v U) = 0 := by
    rw [vert,div_mul_cancel₀ _ (R.v_ne U),add_neg_cancel]
  rw [P,ht,Target.P] at hr
  let t := (-U.y.val/(U.c*U.x)-d)/b
  have hu := h t
  have hv : U.vert (b*t+d) = 0 := by
    unfold t Target.vert
    rw [mul_div_cancel₀ _ hb,sub_add_cancel,div_mul_cancel₀ _ (mul_ne_zero huc hux),
      add_neg_cancel]
  rw [Target.P,hv,P] at hu
  exact le_antisymm (by nlinarith only [hu,sq_nonneg (R.vert U t)])
    (by nlinarith only [hr,sq_nonneg (U.vert (b*(-R.y/R.v U)+d))])

private theorem abs_of_sq {x y : ℝ} (h : x^2 = y^2) : |x| = |y| := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h <;> simp [h]

theorem alignment (hn : 5 ≤ n) (hne : n ≠ 6) {b d : ℚ} (hb : b ≠ 0)
    (hv : (R.v U)^2 = U.A.val*(b:ℝ)^2)
    (h : ∀ t : ℝ, U.P (b*t+d) = R.P U t)
    {k t : ℝ} (he : U.P k = R.P U t) : R.Aligned U k t := by
  have hx := R.minimum_eq U (b := (b:ℝ)) (d := (d:ℝ)) (by exact_mod_cast hb) h
  simp only [Target.av,v,mul_pow,hx] at hv
  have hs := mul_left_cancel₀
    (mul_ne_zero (pow_ne_zero 2 U.c_ne) (pow_ne_zero 2 U.x_ne)) hv
  have hz : |R.z| = |(b:ℝ)| := abs_of_sq hs
  have hq : (direction R.axis).val = ((|b|:ℚ):ℝ) := by rw [R.norm,hz,Rat.cast_abs]
  obtain ⟨hr,hs',ht⟩ := standard hn hne hq
  have hz' : |R.z| = 1 := by rw [← R.norm,ht,Subfield.coe_one]
  refine ⟨hr,hs',hz',abs_of_sq hx,abs_of_sq ?_⟩
  rw [P,Target.P,hx] at he
  linarith

/-- Four exceptional exponents per run family suffice. All remaining
collisions have an axis symmetry and matching coordinates up to signs. -/
theorem exceptions (hn : 5 ≤ n) (hne : n ≠ 6) :
    ∃ S : Finset ℝ, S.card ≤ 4 ∧ ∀ k : ℕ, (k:ℝ) ∉ S → ∀ t : ℚ,
      U.P k = R.P U t → R.Aligned U k t := by
  rcases Twist.collision U.pos.ne' U.ratio (sq_pos_of_ne_zero (R.v_ne U)).ne'
      U.C.val (2*(R.v U)*R.y) (R.x^2+R.y^2) with ⟨S,hS,h⟩|⟨b,d,hb,hv,h,_⟩
  · refine ⟨S,hS,?_⟩
    intro k hk t he
    apply False.elim
    apply hk
    simpa using h k t (by rw [Rat.cast_natCast,Target.eval,Run.eval]; exact he)
  · refine ⟨∅,by simp,fun k _ t he => R.alignment U hn hne (d := d) hb hv ?_ he⟩
    intro z
    simpa only [Target.eval,Run.eval] using h z

end Run
end Compression
end Polygon
