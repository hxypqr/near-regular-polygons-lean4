import Polygon.OrbitShearPathLabel

/-! Cylinder cores give translation letters. A reader can be chosen
uniformly for all such letters by selecting a spelling of each jet.
This records the development, not an interior impact itinerary. -/
noncomputable section
namespace Polygon.Transfer.Shear.Core
open Real OrbitMark OrbitMark.Closing
variable {n : ℕ} [NeZero n]

def realizes (n : ℕ) [NeZero n] (v : Plane) :=
  ∃ l : List (Fin n), ∀ p, develop l p = p + v

open scoped Classical in
def decoder (n : ℕ) [NeZero n] : Path.Reader n := fun A =>
  if h : ∃ l : List (Fin n), Path.Translation l ∧ Path.atom l = A then h.choose else []

lemma letter {v : Plane} (h : realizes n v) :
    ∃ A : Segment ↥(space n), Path.literal (decoder n) (.fixed A) ∧ A.v = v := by
  classical
  obtain ⟨l,hl⟩ := h
  have hv : (Path.atom l).v = v := by
    change develop l 0 = v
    simpa using hl 0
  have ht : Path.Translation l := fun p => (hl p).trans (by rw [hl 0,zero_add])
  have hs : ∃ k : List (Fin n), Path.Translation k ∧ Path.atom k = Path.atom l :=
    ⟨l,ht,rfl⟩
  refine ⟨Path.atom l, ?_, hv⟩
  rw [Path.literal]
  simp only [decoder,dif_pos hs]
  exact hs.choose_spec

def cross (n k : ℕ) (h : k+2 ≤ n) (s : Bool) : Crossing n where
  j := k
  valid := h
  degree := n
  divides := dvd_refl _
  right := s
  number := if s then 2 else -2
  winds := by cases s <;> simp

def Carries (n : ℕ) [NeZero n] (e : Plane) (k : ℕ) :=
  realizes n ((n*circumference n k) • e)

def Turns (n : ℕ) [NeZero n] (e : Plane) (r : ℝ) :=
  ∃ W : Word ↥(space n), Path.literal (decoder n) W ∧ W.wind (0,0) = 1 ∧ Outer n e W r

def Twists (n : ℕ) [NeZero n] (e f : Plane) (s : ℝ) :=
  ∃ W : Word ↥(space n), Path.literal (decoder n) W ∧ W.wind (0,0) = 1 ∧ Nested n e f W 0 s

variable {e f : Plane} {r s : ℝ} {k : ℕ}

lemma Turns.add (h : Turns n e r) (g : Turns n e s) : Turns n e (r+s) := by
  obtain ⟨U,hu,ha,hb⟩ := h
  obtain ⟨W,hw,hc,hd⟩ := g
  exact ⟨.join U W,⟨hu,hw⟩,by rw [Word.wind,ha,hc,one_mul],.join hb hd⟩

lemma Turns.mul (h : Turns n e r) (m : ℕ) (hm : 0 < m) : Turns n e (m*r) := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hh : m = 0
    · simpa [hh] using h
    rw [Nat.cast_succ,add_mul,one_mul]
    exact (ih (by omega)).add h

lemma Twists.add (h : Twists n e f r) (g : Twists n e f s) : Twists n e f (r+s) := by
  obtain ⟨U,hu,ha,hb⟩ := h
  obtain ⟨W,hw,hc,hd⟩ := g
  exact ⟨.join U W,⟨hu,hw⟩,by rw [Word.wind,ha,hc,one_mul],by simpa using Nested.join hb hd⟩

lemma Carries.outer (h : Carries n e k) (hk : k+2 ≤ n) (s : Bool) :
    Turns n e ((if s then 1 else -1) * width n k) := by
  obtain ⟨A,ha,hv⟩ := letter h
  let c := cross n k hk s
  exact ⟨.loops (c.number,0) (.fixed A),ha,by simp [Word.wind],.pass c A hv⟩

lemma Carries.inner (h : Carries n f k) (hk : k+2 ≤ n) (s : Bool)
    (ht : Turns n e (transverse e ((n * circumference n k) • f))) :
    Twists n e f ((if s then 1 else -1) * width n k) := by
  obtain ⟨A,ha,hv⟩ := letter h
  obtain ⟨U,hu,hz,he⟩ := ht
  let c := cross n k hk s
  let W := Word.join U (.fixed A)
  have ho : Outer n e W (transverse e (c.distance • f)) :=
    by simpa [W,c,Crossing.distance,cross] using Outer.join he (Outer.fixed A)
  have hw : (W.eval (0,0)).v = c.distance • f := by
    have h' := W.eval_wind (0,0)
    simp only [Int.cast_zero] at h'
    rw [h']
    change ((U.wind (0,0))*A).v = _
    rw [hz,one_mul]
    exact hv
  exact ⟨.loops (0,-c.number) W,⟨hu,ha⟩,by simp [Word.wind],.inner c ho hw⟩

end Polygon.Transfer.Shear.Core
