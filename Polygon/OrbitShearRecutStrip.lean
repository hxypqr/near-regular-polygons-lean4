import Polygon.OrbitShearRecutDescent

/-! # Finite itineraries in the two vertical cylinder decompositions

The strip with index j has q_j and q_(j+2) on its vertical boundaries
in one tile, and the same lengths in reverse order in the opposite tile.
Place the centre of the first interval at zero and the centre of the
opposite one at half a circumference. Heights in adjacent strips are
measured from their common chord centre. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis.Strips
open Real
variable {n : ℕ}

def height (n i : ℕ) := Unfolding.chord (π/n) i

structure Cell (n : ℕ) where
  j : ℕ
  valid : j+2 ≤ n
  left : Bool
  right : Bool
  u : ℝ
  v : ℝ
  lower : |u| ≤ height n (if left then j+2 else j)/2
  upper : |v| ≤ height n (if right then j else j+2)/2

namespace Cell
variable {C D : Cell n} {x y : ℝ}

def start (C : Cell n) := if C.left then C.j+2 else C.j
def stop (C : Cell n) := if C.right then C.j else C.j+2
def origin (C : Cell n) := C.u + if C.left then circumference n C.j / 2 else 0
def dest (C : Cell n) := C.v + if C.right then circumference n C.j / 2 else 0

def begins (C : Cell n) := |C.u| = height n C.start / 2
def ends (C : Cell n) := |C.v| = height n C.stop / 2

/-- Continue through a chord interior. Only an actual vertical side
allows a return to the same strip through its opposite tile. -/
def follows (C D : Cell n) : Prop :=
  C.stop = D.start ∧ C.v = D.u ∧ |C.v| < height n C.stop/2 ∧
  (C.j = D.j → C.stop = 1 ∨ C.stop+1 = n)

/-- Straight travel on the cylinder. The signed integer records the
vertical deck translation between the two cut points. -/
def crosses (C : Cell n) (x y : ℝ) : Prop :=
  ∃ k : ℤ, y * width n C.j = x * (C.dest - C.origin + k*circumference n C.j)

lemma width_pos (C : Cell n) : 0 < width n C.j := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast (by have := C.valid; omega : 0 < n)
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [← mul_div_assoc,div_lt_iff₀ hn,mul_comm _ π]
  apply mul_lt_mul_of_pos_left _ pi_pos
  exact_mod_cast (show C.j+1 < n by have := C.valid; omega)

theorem crosses.shift (h : C.crosses x y) (a : ℤ) :
    C.crosses x (y + a * (Twist.c n*x)) := by
  obtain ⟨k,hk⟩ := h
  refine ⟨k+a,?_⟩
  rw [add_mul,hk,Int.cast_add,cylinder]
  ring

end Cell

/-- An itinerary has at least one strip. It cannot pass a marked
vertex between its two endpoints. -/
structure Itinerary (n : ℕ) where
  first : Cell n
  more : List (Cell n)
  joins : (first :: more).IsChain Cell.follows
  initial : first.begins
  terminal : ((first :: more).getLast (by simp)).ends

namespace Itinerary
variable {x y : ℝ} {P : Itinerary n}

def casts (P : Itinerary n) (x y : ℝ) : Prop :=
  x = width n P.first.j + (P.more.map (fun C => width n C.j)).sum ∧
    ∀ C ∈ P.first :: P.more, C.crosses x y

lemma casts.positive (h : P.casts x y) : 0 < x := by
  rw [h.1]
  refine add_pos_of_pos_of_nonneg P.first.width_pos (List.sum_nonneg ?_)
  intro a ha
  obtain ⟨C,_,rfl⟩ := List.mem_map.mp ha
  exact C.width_pos.le

lemma casts.twist (h : P.casts x y) (a : ℤ) :
    P.casts x (y + a * (Twist.c n*x)) :=
  ⟨h.1,fun C hC => (h.2 C hC).shift a⟩

lemma casts.untwist (h : P.casts x y) (k : ℕ) :
    P.casts x (y - k * (Twist.c n*x)) := by
  simpa [sub_eq_add_neg] using h.twist (-(k:ℤ))

end Itinerary
end Polygon.Transfer.Shear.Axis.Strips

