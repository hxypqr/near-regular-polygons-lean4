import Polygon.OrbitDensityScaledResidues

/-! # Catalogs for the scaled trace formula

Both strings are specialized on the same grid. The construction of
OrbitInnerCatalog and OrbitShearAlignCatalog only needs the scaled twists. -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark OrbitMark.Closing Order

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

structure ScaledCatalog (hn : 3 ≤ n) (hR : Regular n R) (u : ℝ)
    (target : space n → ℝ) where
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
  twists : ScaledTwists hn hR F D high size count legal
  l : ℕ
  l' : ℕ
  U : Finset (Fin m)
  T : Finset (Fin m)
  z : Fin m
  E : Finset (Fin m × Fin m)
  E' : Finset (Fin m × Fin m)
  w : Fin k → ℝ
  w' : Fin k → ℝ
  o : Fin m → ℕ
  o' : Fin m → ℕ
  first : StringOf F D l' U o' E' w'
  second : StringOf F D l T o E w
  room : l+2 < r
  room' : l'+2 < r
  divides : n ∣ l
  divides' : n ∣ l'
  disjoint : Disjoint U T
  outside : z ∉ U ∪ T
  full : insert z (U ∪ T) = Finset.univ
  chord : (F z).chord = true
  p : Fin m → ℝ
  generic : Mirror.Generic u
  left : Locked n U o' u p
  right : Locked n T o (u+1) p
  last : Lift n (units n (p z)) (u+M n+3/2)
  occurs : ∃ i, surviving D (w' * w) z U i
  alignment : ∀ i, surviving D (w' * w) z U i → ∃ P : Placement n, ∀ g, P.Align g →
    ∀ x, (D i).varied F p (specialized F p) x = target (action n g⁻¹ x)

theorem ScaledCatalog.residues {u : ℝ} {target : space n → ℝ}
    (C : ScaledCatalog hn hR u target) (h₆ : n ≠ 6) (d : ℕ) :
    Nonempty (ResidueData hn hR d u target) := by
  letI := C.nz
  exact C.first.scaled_result C.second C.high h₆ C.size C.room C.room' C.divides C.divides'
    C.disjoint C.outside C.full C.chord C.legal C.generic C.left C.right C.last
    C.count C.twists d C.occurs C.alignment

def ScaledCatalogs (hn : 3 ≤ n) (hR : Regular n R) :=
  ∀ d, 0 < d → d ≤ n → ∃ D : Physical n, ∀ b u, D.toDevelopment.domain.valid b u →
    ∀ choice : Fin d → Mirror.Site n → ℤ, Nonempty (ScaledCatalog hn hR u (D.target hn b u choice))

theorem ScaledCatalogs.traceFormula (h : ScaledCatalogs hn hR) (h₆ : n ≠ 6) : TraceFormula hn hR := by
  intro d hd hk
  obtain ⟨D,hD⟩ := h d hd hk
  refine ⟨D,fun b u hv choice => ?_⟩
  obtain ⟨C⟩ := hD b u hv choice
  exact C.residues h₆ d

end Polygon.Transfer.Shear

namespace Polygon.Transfer.Shear
open OrbitMark OrbitMark.Closing Order
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {d b : ℕ} {j : Fin n} {W : Word ↥(space n)}

/-- Two strings and one labelled chord at the integer parameter `b`.
No assumptions about the outcome of analytic scaled_continuation are required. -/
structure ScaledStrings (hn : 3 ≤ n) (hR : Regular n R) (d b : ℕ) (j : Fin n)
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
  twists : ScaledTwists hn hR F D high size count legal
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

namespace ScaledStrings
variable (C : ScaledStrings hn hR d b j W)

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
    ScaledCatalog hn hR u ((chordModel j W hW S hs hp).target hn b u choice) := by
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
      S.Infinite ∧ ∀ b ∈ S, Nonempty (ScaledStrings hn hR d b j W)) :
    ScaledCatalogs hn hR := by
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

end ScaledStrings
end Polygon.Transfer.Shear
