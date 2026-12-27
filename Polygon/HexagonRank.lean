import Polygon.HexagonBlocks

/-! Lifting the six rank certificates along two specified ring maps.
No homomorphism from a characteristic-zero field to a finite field is
presupposed. Both maps have a common coefficient ring as their source. -/
noncomputable section
namespace Polygon.Hexagon
open Matrix

def width : Fin 6 → ℕ := ![1,6,10,12,8,1]
def block : Fin 6 → Table := ![A1,A2,A3,A4,A5,A6]

lemma block_rank (i : Fin 6) : (matrix (width i) (block i)).det ≠ 0 := by
  fin_cases i
  · exact rank1
  · exact rank2
  · exact rank3
  · exact rank4
  · exact rank5
  · exact rank6

theorem generators : (∑ i, width i) = 38 := by decide

variable {R : Type} [CommRing R] (reduce : R →+* ZMod 10009)
  (embed : R →+* ℂ) (M : ∀ i, Matrix (Fin (width i)) (Fin (width i)) R)

theorem rank_lift (hinj : Function.Injective embed)
    (h : ∀ i, (M i).map reduce = matrix (width i) (block i)) (i : Fin 6) :
    ((M i).map embed).det ≠ 0 := by
  have hn := lift reduce (h i) (block_rank i)
  change (embed.mapMatrix (M i)).det ≠ 0
  rw [← RingHom.map_det]
  exact fun hz => hn (hinj (hz.trans (map_zero embed).symm))

variable {U : Type} [AddCommGroup U] [Module ℝ U]

/-- The projected leading component of a nonzero functional on the
indecomposable quotient. One coordinate vector per functional is enough. -/
structure TopPart (i : Fin 6) where
  v : Fin (width i) → ℂ
  ne : v ≠ 0

theorem rows_span (hinj : Function.Injective embed)
    (h : ∀ i, (M i).map reduce = matrix (width i) (block i))
    (a : ℝ → U)
    (pick : ∀ L : U →ₗ[ℝ] ℝ, L ≠ 0 → Σ i, TopPart i)
    (hwave : ∀ L hL, (∀ t, 0 < t → L (a t) = 0) →
       ((M (pick L hL).1).map embed).mulVec (pick L hL).2.v = 0) :
    Submodule.span ℝ (a '' Set.Ioi 0) = ⊤ := by
  by_contra hn
  obtain ⟨L,hL,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  have ha (t) (ht : 0 < t) : L (a t) = 0 :=
    hker (Submodule.subset_span ⟨t,ht,rfl⟩)
  exact (pick L hL).2.ne (Matrix.eq_zero_of_mulVec_eq_zero
    (rank_lift reduce embed M hinj h _) (hwave L hL ha))

end Polygon.Hexagon
