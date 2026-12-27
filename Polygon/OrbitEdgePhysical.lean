import Polygon.OrbitEdgeInteger
import Polygon.OrbitEdgeTriple

/-! # From the measured chord and the final three links to generation

All terminal placements are matched pointwise against the sum of the
continued measured chord variation, the two central sides and the
independently shifted mirror pairs. The two final residues are taken
inside this argument.
-/

noncomputable section
namespace Polygon
namespace OrbitMark
namespace Closing
namespace Physical
open Module

variable {n : ℕ} [NeZero n] {d : ℕ} (D : Physical n)

/-- The central side of each string counts once. A depth-zero pair
counts this side twice, hence its factor one half. -/
def target (hn : 3 ≤ n) (b u : ℝ) (choice : Fin d → Mirror.Site n → ℤ) (x : space n) :=
  D.variation b u x + (∑ c : Fin 2, (1:ℝ)/2 * (mirrorEdges hn).setting u (c,0) 0 x) +
    ∑ j, ∑ i : Mirror.Site n, (mirrorEdges hn).setting u i (choice j i) x

theorem target_eq (hn : 3 ≤ n) (h : 5 ≤ n) (b u : ℝ)
    (choice : Fin d → Mirror.Site n → ℤ) (x : space n) :
    D.target hn b u choice x = (D.toDevelopment.family h).total hn b u choice x := by
  simp only [target,variation_eq,Family.total,Mirror.Copies.total,Family.fixed,Family.center,
    LinearMap.add_apply,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
  rfl

end Physical
end Closing
end OrbitMark

namespace OrbitFactor.MarkedSeries
open OrbitMark OrbitMark.Closing

variable {n : ℕ} [NeZero n] {hn : 3 ≤ n} {R : Body} {hR : Regular n R}
    (S : MarkedSeries hn hR)

/-- Spectral input before both last residues, on the actual vertex slice. -/
def ThreeLinks : Prop :=
  ∀ d, 0 < d → d ≤ n → ∃ D : Physical n, ∀ b u, D.toDevelopment.domain.valid b u →
    ∀ choice : Fin d → Mirror.Site n → ℤ,
      Nonempty (Triple (Dihedral.invariants hn) (S.fullRow (Dihedral.invariants hn))
        d u (D.target hn b u choice))

theorem wordRelations_of_three (h : 5 ≤ n) (hr : S.ThreeLinks) : S.WordRelations h := by
  intro d hd hk
  obtain ⟨D,hD⟩ := hr d hd hk
  refine ⟨D.toDevelopment,fun b u hv choice => ?_⟩
  obtain ⟨C⟩ := hD b u hv choice
  exact ⟨C.residues h hv.2.2 (D.target_eq hn h b u choice)⟩

theorem generation_from_three (h : 5 ≤ n) (h₆ : n ≠ 6) (hr : S.ThreeLinks) :
    Generation (S.fullRow (Dihedral.invariants hn)) n :=
  S.generation_from_words h h₆ (S.wordRelations_of_three h hr)

end OrbitFactor.MarkedSeries
end Polygon
