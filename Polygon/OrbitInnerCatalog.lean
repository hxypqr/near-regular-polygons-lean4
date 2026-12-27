import Polygon.OrbitInnerFamily

/-! # The catalog with the inner-twist specialization of Section 6

The alignment problem is now posed at zero outer shear on the sides.
The closing chord retains its original positive inner exponent.
-/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark OrbitMark.Closing Order

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

structure TwistCatalog (hn : 3 ≤ n) (hR : Regular n R) (u : ℝ)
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
  twists : IntegerTwists hn hR F D high size count legal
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

theorem TwistCatalog.residues {u : ℝ} {target : space n → ℝ}
    (C : TwistCatalog hn hR u target) (h₆ : n ≠ 6) (d : ℕ) :
    Nonempty (BandResidues hn hR d u target) := by
  letI := C.nz
  exact C.first.inner_result C.second C.high h₆ C.size C.room C.room' C.divides C.divides'
    C.disjoint C.outside C.full C.chord C.legal C.generic C.left C.right C.last
    C.count C.twists d C.occurs C.alignment

def TwistCatalogs (hn : 3 ≤ n) (hR : Regular n R) :=
  ∀ d, 0 < d → d ≤ n → ∃ D : Physical n, ∀ b u, D.toDevelopment.domain.valid b u →
    ∀ choice : Fin d → Mirror.Site n → ℤ, Nonempty (TwistCatalog hn hR u (D.target hn b u choice))

theorem TwistCatalogs.bands (h : TwistCatalogs hn hR) (h₆ : n ≠ 6) : BandFormula hn hR := by
  intro d hd hk
  obtain ⟨D,hD⟩ := h d hd hk
  refine ⟨D,fun b u hv choice => ?_⟩
  obtain ⟨C⟩ := hD b u hv choice
  exact C.residues h₆ d

end Polygon.Transfer.Shear

