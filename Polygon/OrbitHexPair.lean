import Polygon.OrbitWordBounds

/-! # The two competing triangular families

Twelve placements and their reversals for each family give 48
contributions. Only one representative of each family remains in
the projected degree-d moment. -/
noncomputable section
namespace Polygon
namespace Hexagon
open Finset Module Wave Transfer Tail OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {ι : Type} [Fintype ι]

structure Pair (n : ℕ) [NeZero n] where
  family : CircuitFamily n 3 48
  order : Fin 48 ≃ Bool × Fin 24
  sameWeight : ∀ o j, family.W (order.symm (o,j)) = family.W (order.symm (o,0))
  sameVariation : ∀ o j, ∃ g : DihedralGroup n, family.first (order.symm (o,j)) =
    (family.first (order.symm (o,0))).comp (action n g)

namespace Pair

variable (B : Pair n)

def w (o : Bool) := B.family.W (B.order.symm (o,0))
def ξ (o : Bool) := B.family.first (B.order.symm (o,0))

def component (A : Invariants n ι) (d : ℕ) (o : Bool) :=
  B.w o • A.presentationMap.project (power d (B.ξ o))

def row (A : Invariants n ι) (d : ℕ) :=
  B.component A d true + B.component A d false

theorem projected (A : Invariants n ι) (d : ℕ) :
    A.presentationMap.project (moment B.family.W B.family.first d) =
      (24:ℝ) • B.row A d := by
  have h : moment B.family.W B.family.first d =
      ∑ i, B.family.W i • power d (B.family.first i) := by
    funext x
    simp [moment,power,Finset.sum_apply]
  rw [h,map_sum,← Equiv.sum_comp B.order.symm,Fintype.sum_prod_type]
  have he (o : Bool) : (∑ j : Fin 24, A.presentationMap.project
      (B.family.W (B.order.symm (o,j)) • power d (B.family.first (B.order.symm (o,j))))) =
      (24:ℝ) • B.component A d o := by
    have hw (j : Fin 24) : A.presentationMap.project
        (B.family.W (B.order.symm (o,j)) • power d (B.family.first (B.order.symm (o,j)))) =
        B.component A d o := by
      obtain ⟨g,hg⟩ := B.sameVariation o j
      rw [B.sameWeight,map_smul,hg,A.presentationMap_power]
      rfl
    simp only [hw,sum_const,card_univ,Fintype.card_fin]
    norm_cast
  simp only [he,Fintype.sum_bool,row,smul_add]

theorem vanish (A : Invariants n ι) (d : ℕ) (b : Cutoff) (hb : B.family.Bounds hn hR b d)
    (Z : Contours hn hR J) (S : MarkedSeries hn hR) (L : Dual ℝ (Row ι))
    (hd : d ≤ n) (ht : ∀ j ≤ n, d < j → ∀ η, symbol (L.comp A.presentationMap.project) j η = 0)
    (hl : ∀ t, 0 < t → L (S.fullRow A t) = 0) : L (B.row A d) = 0 := by
  have he := hb.localized.estimates Z.disks.estimates
  have hv := moment_vanishing he
    (BandTest.transfer Z S A d he.smooth (b.bandTest hn hR _ _ _ _ _)) hd ht hl
  rw [← apply_moment] at hv
  change L (A.presentationMap.project (moment B.family.W B.family.first d)) = 0 at hv
  rw [B.projected,map_smul,smul_eq_mul] at hv
  exact (mul_eq_zero.mp hv).resolve_left (by norm_num)

end Pair
end Hexagon
end Polygon
