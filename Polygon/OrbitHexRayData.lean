import Polygon.OrbitHexRaw
import Polygon.OrbitHexRays

/-! # A ray and finite-field criterion for the concrete entry data

Both oriented representatives use the same three lengths and the
same ordinary impact parity. Reversal and reflected lifts are already
accounted for by the two orbits in each pair. -/
noncomputable section
namespace Polygon
namespace Hexagon.Concrete
open Real Module OrbitMark OrbitFactor Transfer Wave

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R} {A : Invariants n ι}

structure RayData (P : Pair n) (b : ℕ) : Prop where
  primary : Rays (P.rep true) b (-π/6)
  reflected : Rays (P.rep false) b (π/6)
  parity : (P.rep true).hits % 2 = (P.rep false).hits % 2
  lengths : ∀ j, ((P.rep true).legs j).length 0 = ((P.rep false).legs j).length 0

lemma RayData.calibrate {P : Pair n} {b : ℕ} (h : RayData P b) (ht : n = 6) :
    P.Honeycomb b := by
  apply P.of_rays b ht h.primary h.reflected
  have parity (k : ℕ) : (-1:ℝ)^k = (-1:ℝ)^(k%2) := by
    have h₁ := Nat.mod_add_div k 2
    calc
      _ = (-1:ℝ)^(k%2 + 2*(k/2)) := congrArg (fun j => (-1:ℝ)^j) h₁.symm
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [ordinary,ordinary,parity (P.rep true).hits,parity (P.rep false).hits,h.parity]
  simp only [h.lengths]

theorem Coordinates.of_rays (F : Coordinates A) (P : Fin 12 → Pair n) (ht : n = 6)
    (cut : ∀ i : Fin 6, Fin (width i) → Cutoff)
    (hb : ∀ i j, (P (sample i j)).family.Bounds hn hR (cut i j) (i.val+1))
    (hh : ∀ i, RayData (P i) (trials i))
    (r : ∀ i, Fin (width i) → Fin (width i) → Bool → ZMod 10009)
    (hr : ∀ i j k o, (↑(F.raw P i j k o),r i j k o) ∈ Special.clear both)
    (hs : ∀ i j k, table₁ (sample i j) * r i j k true + table₂ (sample i j) * r i j k false =
      matrix (width i) (block i) j k) : EntryData hn hR A :=
  F.of_raw P cut hb (fun i => (hh i).calibrate ht) r hr hs

end Hexagon.Concrete
end Polygon
