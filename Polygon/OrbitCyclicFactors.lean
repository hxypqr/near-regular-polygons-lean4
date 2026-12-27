import Polygon.OrbitCyclicArms
import Polygon.OrbitWordAngle

/-! # Angular weights of a labelled cyclic order -/
noncomputable section
namespace Polygon.OrbitMark.Closing.CyclicArms
open Wave Real
open scoped Classical

variable {ι : Type} {l n : ℕ} (P : CyclicArms ι l)

lemma translate_both (hn : 5 ≤ n) (A u v : ℝ) :
    Pole.weight (beta n) A (u+M n) (v+M n) = Pole.weight (beta n) A u v := by
  have h := (beta_spec hn).1
  rw [Pole.translated h,← Pole.translated_right h,
    show v + M n + M n = v + 2*M n by ring,Pole.weight_period h]

/-- Departure and arrival expressed in units of the exterior angle.
The common parity sign has been split off. -/
def depart (n : ℕ) (s : Bool) (t : ℝ) := if s then t + M n else t
def arrive (n : ℕ) (s : Bool) (t : ℝ) := if s then t else t + M n

def edge (n : ℕ) (a b : ι) (u v : ℝ) :=
  if P.pos a + 1 = P.pos b then
    -Transfer.diffraction n (2*π/n * arrive n (P.sign a) u) (2*π/n * depart n (P.sign b) v)
  else 1

lemma angle (hn : 5 ≤ n) (s t : Bool) (u v : ℝ) :
    -Transfer.diffraction n (2*π/n * arrive n s u) (2*π/n * depart n t v) =
      if s = t then Pole.link (beta n) (amplitude n) u v
      else Pole.weight (beta n) (amplitude n) u v := by
  rw [Transfer.diffraction_pole hn,neg_neg]
  cases s <;> cases t <;> simp [arrive,depart]
  · exact Pole.translated (beta_spec hn).1 _ _ _
  · exact translate_both hn _ _ _
  · exact Pole.translated_right (beta_spec hn).1 _ _ _

theorem pair (hl : 4 ≤ l) (hn : 5 ≤ n) (a b : ι) (u v : ℝ) :
    P.edge n a b u v * P.edge n b a v u = Contact.factor n u v (P.contact a b) := by
  have hd (h : P.pos a + 1 = P.pos b) (k : P.pos b + 1 = P.pos a) : False := by
    rw [← h] at k
    have he : (2:ZMod l) = 0 := by
      apply add_left_cancel (a := P.pos a)
      linear_combination k
    have he' : ((2:ℕ):ZMod l) = 0 := by simpa using he
    have := Nat.le_of_dvd (by decide : 0 < 2) ((ZMod.natCast_eq_zero_iff 2 l).mp he')
    omega
  unfold edge contact Near
  rw [angle hn,angle hn,Pole.link_symm _ _ v u,Pole.weight_symm _ _ v u]
  simp only [eq_comm (a := P.sign b) (b := P.sign a)]
  by_cases h : P.pos a + 1 = P.pos b
  · simp only [if_pos h,if_neg (hd h),mul_one,or_iff_left (hd h)]
    split <;> rfl
  simp only [h,↓reduceIte,one_mul,false_or]
  split_ifs <;> rfl

end Polygon.OrbitMark.Closing.CyclicArms
