import Polygon.OrbitShearAlignModel
import Polygon.OrbitInnerCatalog

/-! # Deriving the entire inner-twist catalog from integer winding data

The initial strings are independent of all real angle specializations
and grid choices. Their lengths, endpoint frames, and the side formulas
determine every aligned term. -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark OrbitMark.Closing Order
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {d b : ℕ} {j : Fin n} {W : Word ↥(space n)}

/-- Two strings and one labelled chord at the integer parameter `b`.
No assumptions about the outcome of analytic continuation are required. -/
structure IntegerStrings (hn : 3 ≤ n) (hR : Regular n R) (d b : ℕ) (j : Fin n)
    (W : Word ↥(space n)) where
  m : ℕ
  r : ℕ
  k : ℕ
  [nz : NeZero r]
  A : Piece n → Prop
  F : Fin m → Label n A
  D : Fin k → Order n r (Fin m)
  high : 5 ≤ n
  count : 0 < k
  size : 4 ≤ r
  legal : ∀ i, (D i).legal F
  twists : IntegerTwists hn hR F D high size count legal
  U : Finset (Fin m)
  T : Finset (Fin m)
  z : Fin m
  E : Finset (Fin m × Fin m)
  E' : Finset (Fin m × Fin m)
  w : Fin k → ℝ
  w' : Fin k → ℝ
  o : Fin m → ℕ
  o' : Fin m → ℕ
  first : StringOf F D (2*(d*n)) U o' E' w'
  second : StringOf F D (2*(d*n)) T o E w
  room : 2*(d*n)+2 < r
  disjoint : Disjoint U T
  outside : z ∉ U ∪ T
  full : insert z (U ∪ T) = Finset.univ
  chord : (F z).chord = true
  vertex : (F z).j = j
  word : (F z).word = W
  index : (F z).b = b
  occurs : ∃ i, surviving D (w' * w) z U i
  strip : ∀ i ∈ U ∪ T, (F i).Strip hn

namespace IntegerStrings
variable (C : IntegerStrings hn hR d b j W)

include C in
theorem untwisted : W.wind (0,0) = 1 := by
  rw [← C.word]
  exact (C.F C.z).winding.base

include C in
theorem positive : 0 < b := by
  rw [← C.index]
  exact (C.F C.z).positive

def catalog (hW : W.wind (0,0) = 1) (S : Set ℕ) (hs : S.Infinite)
    (hp : ∀ a ∈ S, 0 < a) {u : ℝ} (hu : Mirror.Generic u)
    (choice : Fin d → Mirror.Site n → ℤ) :
    TwistCatalog hn hR u ((chordModel j W hW S hs hp).target hn b u choice) := by
  letI := C.nz
  obtain ⟨hU,hT,hz⟩ := grid_locked choice C.disjoint C.outside C.o' C.o u
  have div : n ∣ 2*(d*n) := dvd_mul_of_dvd_right (dvd_mul_left n d) 2
  refine { m := C.m, r := C.r, k := C.k, nz := C.nz, A := C.A, F := C.F, D := C.D
           high := C.high, count := C.count, size := C.size, legal := C.legal, twists := C.twists
           l := 2*(d*n), l' := 2*(d*n), U := C.U, T := C.T, z := C.z
           E := C.E, E' := C.E', w := C.w, w' := C.w', o := C.o, o' := C.o'
           first := C.first, second := C.second, room := C.room, room' := C.room
           divides := div, divides' := div, disjoint := C.disjoint, outside := C.outside
           full := C.full, chord := C.chord, p := gridParams C.U C.T C.o' C.o choice u
           generic := hu, left := hU, right := hT, last := hz, occurs := C.occurs
           alignment := ?_ }
  apply C.first.physical_alignment choice C.second C.high C.room C.disjoint C.outside
    C.full C.chord C.legal hu C.strip
  intro x
  have he := chordModel_form (C.F C.z) C.chord C.vertex C.word hW S hs hp u x
  rwa [C.index] at he

theorem catalogs
    (h : ∀ d : ℕ, 0 < d → d ≤ n → ∃ (j : Fin n) (W : Word ↥(space n)) (S : Set ℕ),
      S.Infinite ∧ ∀ b ∈ S, Nonempty (IntegerStrings hn hR d b j W)) :
    TwistCatalogs hn hR := by
  intro d hd hk
  obtain ⟨j,W,S,hs,hS⟩ := h d hd hk
  obtain ⟨a,ha⟩ := hs.nonempty
  obtain ⟨C⟩ := hS a ha
  have hp (b) (hb : b ∈ S) := (hS b hb).some.positive
  refine ⟨chordModel j W C.untwisted S hs hp,?_⟩
  intro b u hv choice
  obtain ⟨a',ha',rfl⟩ := hv.1
  obtain ⟨C'⟩ := hS a' ha'
  exact ⟨C'.catalog C.untwisted S hs hp hv.2.2 choice⟩

end IntegerStrings
end Polygon.Transfer.Shear

