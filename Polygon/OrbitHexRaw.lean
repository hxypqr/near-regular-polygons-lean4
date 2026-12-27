import Polygon.OrbitHexCoordinates
import Polygon.OrbitHexTables

/-! # A criterion using the individual unweighted families

All modular combinations use the explicit weight tables. The
remaining arithmetic check is specialization of the individual
power evaluations and their finite-field sums. -/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete
open Real Module OrbitMark OrbitFactor Transfer Wave

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {A : Invariants n ι}

namespace Coordinates

variable (F : Coordinates A) (P : Fin 12 → Pair n)

def raw (i : Fin 6) (j k : Fin (width i)) (o : Bool) : ℝ :=
  A.presentationMap.project (power (i.val+1) ((P (sample i j)).ξ o)) (F.dual i k)

theorem entries_eq (i : Fin 6) (j k : Fin (width i)) :
    F.entries P i j k =
      w₁ (trials (sample i j)) * F.raw P i j k true +
      w₂ (trials (sample i j)) * F.raw P i j k false := by
  simp only [entries,raw,Pair.normalizedRow,_root_.add_apply,_root_.smul_apply,smul_eq_mul]

theorem compatible (i : Fin 6) (j k : Fin (width i)) (x y : ZMod 10009)
    (hx : (↑(F.raw P i j k true),x) ∈ Special.clear both)
    (hy : (↑(F.raw P i j k false),y) ∈ Special.clear both)
    (hs : table₁ (sample i j) * x + table₂ (sample i j) * y = matrix (width i) (block i) j k) :
    Compatible i j k (F.entries P i j k) := by
  let a : Coeff := ⟨(_,x),hx⟩
  let b : Coeff := ⟨(_,y),hy⟩
  let c := lift₁ (sample i j) * a + lift₂ (sample i j) * b
  have he : embed c = F.entries P i j k := by
    unfold c
    rw [map_add,map_mul,map_mul,weight₁,weight₂,entries_eq,
      Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_mul]
    rfl
  have hr : reduce c = matrix (width i) (block i) j k := by
    unfold c
    rw [map_add,map_mul,map_mul,(weights_mod _).1,(weights_mod _).2]
    exact hs
  have hu : c.val = (↑(F.entries P i j k),matrix (width i) (block i) j k) :=
    Prod.ext he hr
  unfold Compatible
  rw [← hu]
  exact c.property

theorem of_raw (cut : ∀ i : Fin 6, Fin (width i) → Cutoff)
    (hb : ∀ i j, (P (sample i j)).family.Bounds hn hR (cut i j) (i.val+1))
    (hh : ∀ i, (P i).Honeycomb (trials i))
    (r : ∀ i, Fin (width i) → Fin (width i) → Bool → ZMod 10009)
    (hr : ∀ i j k o, (↑(F.raw P i j k o),r i j k o) ∈ Special.clear both)
    (hs : ∀ i j k, table₁ (sample i j) * r i j k true + table₂ (sample i j) * r i j k false =
      matrix (width i) (block i) j k) : EntryData hn hR A :=
  F.data P cut hb hh (fun i j k => F.compatible P i j k _ _ (hr i j k true) (hr i j k false) (hs i j k))

end Coordinates
end Hexagon.Concrete
end Polygon
