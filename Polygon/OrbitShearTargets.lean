import Polygon.OrbitShearField
import Polygon.OrbitEdgeInteger

/-! Arithmetic targets for both kinds of arms. Side arms use an
inner shear in direction −θ, while the closing chord uses 2θ. -/

noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark.Closing Unfolding Filter
open Compression (Target)
variable {n b : ℕ}

def turns (n b : ℕ) : ℝ := 2*(n:ℝ)*b

def sx (n b : ℕ) := turns n b * sin (2*Twist.angle n)
def sy (n b : ℕ) := 1 + turns n b * (1 + cos (2*Twist.angle n))

lemma slope_coordinate (hn : 5 ≤ n) (b : ℕ) : Twist.c n * sx n b = 2*(sy n b-1) := by
  have h := (Twist.trig_pos hn).1
  rw [Twist.c,sx,sy,cot_eq_cos_div_sin,sin_two_mul,cos_two_mul]
  field_simp
  ring

lemma sx_pos (hn : 5 ≤ n) (hb : 0 < b) : 0 < sx n b := by
  have h := (Twist.trig_pos hn).2.2.1
  unfold sx turns
  positivity

lemma side_ratio (hn : 5 ≤ n) (hne : n ≠ 6) (hb : 0 < b) :
    Irrational (2*sy n b/(Twist.c n*sx n b)) := by
  rintro ⟨r,hr⟩
  have hs := mul_pos (Twist.trig_pos hn).2.2.2 (sx_pos hn hb)
  rw [eq_div_iff hs.ne',slope_coordinate hn] at hr
  have hr' : (r:ℝ) - 1 ≠ 0 := by intro h; rw [sub_eq_zero.mp h] at hr; linarith
  have hl : 0 < turns n b := by unfold turns;positivity
  apply Twist.irrational_cosine hn hne
  refine ⟨1/((r-1)*(2*(n:ℚ)*b))-1,?_⟩
  push_cast
  change 1/(((r:ℝ)-1)*turns n b)-1 = _
  rw [sub_eq_iff_eq_add,div_eq_iff (mul_ne_zero hr' hl.ne')]
  unfold sy at hr
  linarith

theorem side_target (hn : 5 ≤ n) (hne : n ≠ 6) (hb : 0 < b) :
    ∃ U : Target n, U.x = sx n b ∧ U.y.val = sy n b ∧ U.c = Twist.c n := by
  have ht : turns n b ∈ ground n := by
    exact (ground n).mul_mem ((ground n).mul_mem (by norm_num) (by simp)) (by simp)
  have hc : cos (2*Twist.angle n) ∈ ground n := by
    rw [cos_two_mul]
    exact (ground n).sub_mem ((ground n).mul_mem (by norm_num)
      ((ground n).pow_mem (cos_mem n) 2)) (ground n).one_mem
  have hy : sy n b ∈ ground n := (ground n).add_mem (ground n).one_mem
    ((ground n).mul_mem ht ((ground n).add_mem (ground n).one_mem hc))
  have hx : sx n b ^ 2 ∈ ground n := by
    rw [sx,mul_pow]
    exact (ground n).mul_mem ((ground n).pow_mem ht 2) (sin_sq_mem hc)
  have hw : Twist.c n*sx n b ∈ ground n := by
    rw [slope_coordinate hn]
    exact (ground n).mul_mem (by norm_num) ((ground n).sub_mem hy (ground n).one_mem)
  exact ⟨⟨sx n b,⟨sy n b,hy⟩,Twist.c n,(sx_pos hn hb).ne',(Twist.trig_pos hn).2.2.2.ne',
    hx,hw,side_ratio hn hne hb⟩,rfl,rfl,rfl⟩

/-- The flag is true for the span-two chord and false for a side. -/
def X (n : ℕ) (chord : Bool) (b : ℕ) := if chord then horizontal n b else sx n b
def Y (n : ℕ) (chord : Bool) (b : ℕ) := if chord then vertical n b else sy n b

def Matches (chord : Bool) (b : ℕ) (U : Target n) : Prop :=
  U.x = X n chord b ∧ U.y.val = Y n chord b ∧ U.c = Twist.c n

theorem targets (hn : 5 ≤ n) (hne : n ≠ 6) (chord : Bool) :
    ∀ᶠ b in atTop, ∃ U : Target n, Matches chord b U := by
  cases chord with
  | false =>
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact side_target hn hne hb
  | true =>
    filter_upwards [Compression.transported hn hne (r:=2) (Or.inr rfl)] with b h
    obtain ⟨U,hx,hy,hc⟩ := h
    rw [Compression.u_two hn] at hx hy
    exact ⟨U,hx,hy,hc⟩

def outerY (n : ℕ) (chord : Bool) (a b : ℕ) := Y n chord b + scale n*a*X n chord b

lemma Matches.value {U : Target n} {chord : Bool} (h : Matches chord b U) (a : ℕ) :
    U.P (↑(2*n*a : ℕ)) = X n chord b ^ 2 + outerY n chord a b ^ 2 := by
  rw [Target.P,Target.vert,h.1,h.2.1,h.2.2,outerY,scale,Twist.c,Twist.angle]
  push_cast
  ring

end Polygon.Transfer.Shear
