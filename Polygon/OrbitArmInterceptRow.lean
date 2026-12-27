import Polygon.OrbitArmInterceptEdge
import Polygon.OrbitArmExplicit
import Polygon.OrbitArmMargins

/-! # Certifying the physical passage through a row by just two inequalities -/
noncomputable section
namespace Polygon.Transfer.Shear.Core.Arms
open Real OrbitMark
open scoped Fin.CommRing
variable {n h k r d : ℕ} {e b : Plane} {S o l X T Z : ℝ}

lemma even_width (hn : 5 ≤ n) (hh : 1 ≤ h ∧ h < n) : |co n h| ≤ C n*w n h := by
  have hw (j : ℕ) (hj : j ≤ n) : 0 ≤ w n j := by
    rcases hj.eq_or_lt with hj | hj
    · have h₀ : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      rw [hj,w,Twist.angle,show (n:ℝ)*(π/n)=π by field_simp,sin_pi]
    rcases Nat.eq_zero_or_pos j with rfl | hj'
    · simp [w]
    exact (width_pos hj' hj).le
  have hw₁ := (base hn).1
  cases h with
  | zero => omega
  | succ h =>
    have h₁ : 0 ≤ margin n (h+1) (-1) 1 := by
      rw [margin_plus hn]
      exact div_nonneg (hw _ (by omega)) (by positivity)
    have h₂ : 0 ≤ margin n (h+1) (-1) (-1) := by
      rw [margin_minus hn]
      exact div_nonneg (hw _ (by omega)) (by positivity)
    unfold margin at h₁ h₂
    apply abs_le.mpr
    constructor <;> linarith

private lemma tests (hn : 5 ≤ n) (hS : S = 1 ∨ S = -1) (ho : o = 1 ∨ o = -1)
    (hh : r+1 = 1 ∨ 1 ≤ h ∧ h < n)
    (hp : Pass (T-l*Z) (T+((r+1:ℕ):ℝ)*(C n*w n h)-l*(Z+w n h))
      (margin n h S o) (margin n h S ((-1:ℝ)^r*o))) :
    ∀ j ≤ r,
      0 < T+(j:ℝ)*(C n*w n h)-l*Z+(C n*w n h-S*((-1:ℝ)^j*o)*co n h)/2 ∧
      T+(j:ℝ)*(C n*w n h)-l*Z+(C n*w n h+S*((-1:ℝ)^j*o)*co n h)/2-l*w n h < 0 := by
  let u (j : ℕ) := S*((-1:ℝ)^j*o)*co n h
  rcases hh with hr|hh
  · intro j hj
    obtain rfl : r = 0 := by omega
    obtain rfl : j = 0 := by omega
    rcases hp with ⟨ha,hb⟩
    norm_num [margin] at ha hb ⊢
    constructor <;> linarith
  have hu (j : ℕ) (_ : j ≤ r) : |u j| ≤ |co n h| := by
    rcases hS with rfl|rfl <;> rcases ho with rfl|rfl <;> simp [u,abs_mul,abs_pow]
  have htest := row_test (D:=T-l*Z) (δ:=l*w n h) hu (even_width hn hh)
  have hrow := htest (by
    rcases hp with ⟨ha,hb⟩
    simp only [margin,u,pow_zero,one_mul,Nat.cast_succ] at ha hb ⊢
    constructor <;> linarith)
  intro j hj
  obtain ⟨ha,hb⟩ := hrow j hj
  unfold u at ha hb
  constructor <;> linarith

variable [NeZero n] {p : List (Fin n)} {i : Fin n}

lemma Track.row (hn : 5 ≤ n) (a : Track b e S l X p i h o T Z)
    (hr : 0 < r) (hh : r = 1 ∨ 1 ≤ h ∧ h < n) (hd : 2*d = h+k)
    (hj : Jump h k S ((-1:ℝ)^(r-1)*o))
    (hp : Pass (T-l*Z) (T+(r:ℝ)*(C n*w n h)-l*(Z+w n h))
      (margin n h S o) (margin n h S ((-1:ℝ)^(r-1)*o))) :
    Track b e S l X (p ++ row i h r) (i+((r-1:ℕ):Fin n)*(h:Fin n)+(d:Fin n))
      k ((-1:ℝ)^r*o) (T+(r:ℝ)*(C n*w n h)) (Z+w n h) := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  rw [Nat.succ_sub_one] at hj hp ⊢
  have hall := tests hn a.direction a.orientation hh hp
  have hrow (j : ℕ) (hj : j ≤ r) :
      Track b e S l X (p ++ Arms.row i h j) (i+(j:Fin n)*(h:Fin n)) h
        ((-1:ℝ)^j*o) (T+(j:ℝ)*(C n*w n h)) Z := by
    induction j with
    | zero => simpa [Arms.row] using a
    | succ j ih =>
      have b₁ := ih (by omega)
      obtain ⟨ht,hu⟩ := hall j (by omega)
      have hcut := b₁.cross hn a.unit a.direction a.positive ht hu
      rw [row_add,show Arms.row (i+(j:Fin n)*(h:Fin n)) h 1 =
          [i+(j:Fin n)*(h:Fin n)] by rfl,← List.append_assoc]
      refine ⟨?_,a.unit,a.direction,a.positive,b₁.cuts.snoc hn hcut⟩
      rw [Nat.cast_succ,Nat.cast_succ,add_mul,add_mul,one_mul,one_mul,
        ← add_assoc,← add_assoc,pow_succ,mul_neg_one,neg_mul]
      exact b₁.same hn
  have b₁ := hrow r le_rfl
  obtain ⟨ht,hu⟩ := hall r le_rfl
  have hcut := b₁.cross hn a.unit a.direction a.positive ht hu
  rw [Nat.succ_eq_add_one r,row_add,show Arms.row (i+(r:Fin n)*(h:Fin n)) h 1 =
      [i+(r:Fin n)*(h:Fin n)] by rfl,← List.append_assoc]
  refine ⟨?_,a.unit,a.direction,a.positive,b₁.cuts.snoc hn hcut⟩
  rw [Nat.cast_succ,add_mul,one_mul,← add_assoc,pow_succ,mul_neg_one,neg_mul]
  exact b₁.jump hn hd hj

end Polygon.Transfer.Shear.Core.Arms
