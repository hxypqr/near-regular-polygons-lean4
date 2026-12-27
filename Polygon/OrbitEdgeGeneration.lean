import Polygon.OrbitEdgeFamily
import Polygon.OrbitEdgeResidue

/-! # Full generation from the two-string residue relation

The edge coordinates, the rotating gauge, transverse choice of parameters,
moment projection, and matching of surviving dihedral copies are proved
on the marked slice. The analytical input is the residue relation for
the transported arms.
-/

noncomputable section
namespace Polygon
open OrbitMark OrbitMark.Closing OrbitFactor

namespace OrbitMark.Closing

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

/-- For each degree the same chord family supplies every independent
choice of the shifts in the two strings. -/
def Relations (hn : 3 ≤ n) (A : Invariants n ι) (a : ℝ → Row ι) : Prop :=
  ∀ d, 0 < d → d ≤ n → ∃ F : Family n,
    ∀ b u, F.domain.valid b u → ∀ choice : Fin d → Mirror.Site n → ℤ,
      Nonempty (Residues A a d u (F.total hn b u choice))

theorem generation {hn : 3 ≤ n} {A : Invariants n ι} {a : ℝ → Row ι}
    (h : 5 ≤ n) (h₆ : n ≠ 6) (hr : Relations hn A a) : Generation a n := by
  have hi (d : ℕ) (hd : 0 < d) (hk : d ≤ n) :
      ∃ c : Wave.Configuration (mirrorEdges hn) d,
        ∀ choice, Nonempty (Wave.FinalResidue A.presentationMap a d (c.total choice)) := by
    obtain ⟨F,hF⟩ := hr d hd hk
    refine F.configuration hn h h₆ d (fun ζ =>
      Nonempty (Wave.FinalResidue A.presentationMap a d ζ)) ?_
    intro b u hv choice
    obtain ⟨S⟩ := hF b u hv choice
    exact ⟨S.finish h hv.2.2⟩
  choose c hc using hi
  exact .residue h h₆ (mirrorEdges hn) A.presentationMap A.presentationMap_one c hc

end OrbitMark.Closing

namespace OrbitFactor.MarkedSeries
variable {n : ℕ} [NeZero n] {hn : 3 ≤ n} {R : Body} {hR : Regular n R}
    (S : MarkedSeries hn hR)

def MirrorRelations : Prop :=
  Relations hn (Dihedral.invariants hn) (S.fullRow (Dihedral.invariants hn))

theorem generation (h : 5 ≤ n) (h₆ : n ≠ 6) (hr : S.MirrorRelations) :
    Generation (S.fullRow (Dihedral.invariants hn)) n :=
  Closing.generation h h₆ hr

theorem span (h : 5 ≤ n) (h₆ : n ≠ 6) (hr : S.MirrorRelations) :
    Submodule.span ℝ (S.fullRow (Dihedral.invariants hn) '' Set.Ioi 0) = ⊤ :=
  (S.generation h h₆ hr).span

end OrbitFactor.MarkedSeries
end Polygon
