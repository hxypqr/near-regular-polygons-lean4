import Polygon.OrbitShearRecutCentral

/-! # Endpoint choices in a central cylinder crossing

If a marked endpoint is on the dividing wall, the adjacent tile may
be used there without creating a reflection of duration zero. All
proper wall crossings then have strict margins on both sides. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real
open scoped Classical
variable {n : ℕ} {C : Cell n} {m : ℝ}

/-- The half-length of the left chord. For the right chord use !b. -/
def half (n j : ℕ) (b : Bool) := height n (if b then j+2 else j)/2

lemma half_ge_zero (hn : 5 ≤ n) {j : ℕ} (hj : j+2 ≤ n) (b : Bool) : 0 ≤ half n j b :=
  div_nonneg (height_nonneg hn (by split <;> omega)) (by norm_num)

lemma half_sum (n j : ℕ) (b : Bool) :
    half n j b + half n j (!b) = circumference n j/2 := by
  cases b <;> simp [half,height,circumference] <;> ring

def switch (s : ℝ) := s = 1 ∨ s = -1

lemma switch.abs {s : ℝ} (hs : switch s) : |s| = 1 := by
  rcases hs with rfl|rfl <;> simp

/-- A passage with positive travel time on every occupied tile. -/
structure Route (C : Cell n) (m : ℝ) where
  a : Bool
  b : Bool
  u : ℝ
  v : ℝ
  enter : if C.begins then |u| = half n C.j a else a = C.left ∧ u = C.u
  leave : if C.ends then |v| = half n C.j (!b) else b = C.right ∧ v = C.v
  path : (a = b ∧ m * width n C.j = v-u) ∨
    (b = !a ∧ ∃ s : ℝ, switch s ∧ s*u < half n C.j a ∧ -s*v < half n C.j a ∧
      m * width n C.j = v-u+s*(half n C.j a + half n C.j (!a)))

lemma Cell.in_left (C : Cell n) : half n C.j C.left = height n C.start/2 := rfl
lemma Cell.out_right (C : Cell n) : half n C.j (!C.right) = height n C.stop/2 := by
  unfold half Cell.stop
  cases C.right <;> rfl

lemma Cell.enter (C : Cell n) :
    if C.begins then |C.u| = half n C.j C.left else C.left = C.left ∧ C.u = C.u := by
  split <;> [assumption;exact ⟨rfl,rfl⟩]

lemma Cell.leave (C : Cell n) :
    if C.ends then |C.v| = half n C.j (!C.right) else C.right = C.right ∧ C.v = C.v := by
  rw [out_right]
  split <;> [assumption;exact ⟨rfl,rfl⟩]

lemma Route.left_inside (R : Route C m) (hi : ¬C.begins) :
    |R.u| < half n C.j R.a := by
  have h := R.enter
  rw [if_neg hi] at h
  obtain ⟨ha,hu⟩ := h
  rw [ha,hu]
  exact C.lower.lt_of_ne hi

lemma Route.right_inside (R : Route C m) (he : ¬C.ends) :
    |R.v| < half n C.j (!R.b) := by
  have h := R.leave
  rw [if_neg he] at h
  obtain ⟨hb,hv⟩ := h
  rw [hb,hv,C.out_right]
  exact C.upper.lt_of_ne he

lemma Route.lower (R : Route C m) : |R.u| ≤ half n C.j R.a := by
  by_cases h : C.begins
  · exact le_of_eq (by simpa [h] using R.enter)
  exact (R.left_inside h).le

lemma Route.upper (R : Route C m) : |R.v| ≤ half n C.j (!R.b) := by
  by_cases h : C.ends
  · exact le_of_eq (by simpa [h] using R.leave)
  exact (R.right_inside h).le

lemma route_switch (hn : 5 ≤ n) (hb : C.right = !C.left) {s : ℝ} (hs : switch s)
    (hz : m * width n C.j = C.v-C.u+s*(half n C.j C.left + half n C.j (!C.left))) :
    Nonempty (Route C m) := by
  let A := half n C.j C.left
  let B := half n C.j (!C.left)
  have he : 0 ≤ B := half_ge_zero hn C.valid _
  have hl : s*C.u ≤ A := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,hs.abs,one_mul]
    exact C.lower
  have hv : height n C.stop/2 = A := by rw [← C.out_right,hb,Bool.not_not]
  have hr : -s*C.v ≤ A := by
    apply le_trans (le_abs_self _)
    rw [abs_mul,abs_neg,hs.abs,one_mul,← hv]
    exact C.upper
  change m*width n C.j = C.v-C.u+s*(A+B) at hz
  rcases hl.eq_or_lt with hl|hl
  · have hu : C.u = s*A := by rcases hs with rfl|rfl <;> linarith
    have hi : C.begins := by
      change |C.u| = A
      rw [hu,abs_mul,hs.abs,one_mul,abs_of_nonneg (show 0 ≤ A by exact half_ge_zero hn C.valid _)]
    refine ⟨C.right,C.right,-s*B,C.v,?_,C.leave,.inl ⟨rfl,?_⟩⟩
    · rw [if_pos hi,hb,abs_mul,abs_neg,hs.abs,one_mul,abs_of_nonneg he]
    · rw [hu] at hz
      linarith
  rcases hr.eq_or_lt with hr|hr
  · have hu : C.v = -s*A := by rcases hs with rfl|rfl <;> linarith
    have ht : C.ends := by
      rw [Cell.ends,hv,hu,abs_mul,abs_neg,hs.abs,one_mul,abs_of_nonneg (show 0 ≤ A by exact half_ge_zero hn C.valid _)]
    refine ⟨C.left,C.left,C.u,s*B,C.enter,?_,.inl ⟨rfl,?_⟩⟩
    · rw [if_pos ht,abs_mul,hs.abs,one_mul,abs_of_nonneg he]
    · rw [hu] at hz
      linarith
  exact ⟨C.left,C.right,C.u,C.v,C.enter,C.leave,.inr ⟨hb,s,hs,hl,hr,hz⟩⟩

lemma Cell.routes (hn : 5 ≤ n) (h : C.simple m) : Nonempty (Route C m) := by
  unfold simple at h
  dsimp only at h
  split_ifs at h with hb
  · exact ⟨C.left,C.right,C.u,C.v,C.enter,C.leave,.inl ⟨hb,h⟩⟩
  have he : C.right = !C.left := by
    cases hl : C.left <;> cases hr : C.right <;> simp_all
  rcases h with h|h
  · exact route_switch hn he (.inl rfl) (by rw [half_sum];linarith)
  · exact route_switch hn he (.inr rfl) (by rw [half_sum];linarith)

end Polygon.Transfer.Shear.Axis.Strips

