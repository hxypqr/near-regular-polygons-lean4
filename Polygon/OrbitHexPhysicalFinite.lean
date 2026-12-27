import Polygon.OrbitHexPhysical
import Polygon.OrbitHexPhysicalJet
import Polygon.OrbitHexPhysicalStrip

/-! Evaluating the actual weighted row by a finite recursion on the
smallword indices, without differentiation of functions. -/
noncomputable section
namespace Polygon.Hexagon.Physical
open Real OrbitMark OrbitFactor Transfer Wave Concrete

variable {b : ℕ} {ι : Type} [Fintype ι] {A : Invariants 6 ι}
    {R : Body} {hn : 3 ≤ 6} {hR : Regular 6 R}

lemma last_deriv (hb : 0 < b) (o : Bool) (x : space 6) :
    HasDerivAt (fun t : ℝ => lastArm b o (t • x))
      (diff (lastArm b o) (√3*√(radicand b)) x) 0 := by
  rw [side20 hb]
  have hd : HasFDerivAt (leg20 hb o).length
      (diff (leg20 hb o).length (√3*√(radicand b))) ((0:ℝ) • x) := by
    rw [zero_smul]
    exact hasDiff _ (L20 hb o)
  have h := hd.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const x)
  rw [one_smul] at h
  exact h

lemma last_diff (hb : 0 < b) (x : space 6) :
    diff (lastArm b false) (√3*√(radicand b)) x =
      diff (lastArm b true) (√3*√(radicand b)) (action 6 swap02 x) := by
  have h := last_deriv hb false x
  simp only [last_reflected,map_smul] at h
  exact h.unique (last_deriv hb true _)

def value (b : ℕ) (o : Bool) (x : space 6) :=
  scalar 0 1 (strip 4 4 (2*(12*17))).reverse (√(radicand 17)) x +
  scalar 1 2 (strip 0 2 (2*(12*24))) (√(radicand 24)) x +
  scalar 0 2 (strip 5 3 (2*(12*b)) ++ strip 5 5 (2*(12*b))).reverse
    (√3*√(radicand b)) (if o then x else action 6 swap02 x)

theorem row_value (hb : 0 < b) (o : Bool) (x : space 6) : row b o x = value b o x := by
  change diff (arm 0 1 (aux01 17)) (√(radicand 17)) x +
    diff (arm 1 2 (aux12 24)) (√(radicand 24)) x +
    diff (lastArm b o) (√3*√(radicand b)) x = _
  rw [value,smallword01,smallword12,smallword02,scalar_correct,scalar_correct]
  congr 1
  cases o
  · rw [last_diff hb]
    exact scalar_correct 0 2 (aux02 b) (√3*√(radicand b)) (action 6 swap02 x)
  · exact scalar_correct 0 2 (aux02 b) (√3*√(radicand b)) x

lemma power_value (hb : 0 < b) (o : Bool) (d : ℕ) :
    power d (row b o) = (fun x => value b o x ^ d) := by
  funext x
  simp only [power,row_value hb]

theorem weighted_value (hb : 0 < b) (d : ℕ) :
    weighted A b d = A.presentationMap.project
      (fun x => w₁ b * value b true x ^ d + w₂ b * value b false x ^ d) := by
  rw [weighted,power_value hb,power_value hb,← map_smul,← map_smul,← map_add]
  rfl

def cell (F : Concrete.Coordinates A) (i : Fin 6) (j k : Fin (width i)) (o : Bool) :=
  A.presentationMap.project (fun x => value (trials (sample i j)) o x ^ (i.val+1)) (F.dual i k)

lemma raw_cell (F : Concrete.Coordinates A) (i : Fin 6) (j k : Fin (width i)) (o : Bool) :
    raw F i j k o = cell F i j k o := by
  rw [raw,power_value (trials_pos _),cell]

theorem data_of_cells (hb : Bounds hn hR) (F : Concrete.Coordinates A)
    (r : ∀ i, Fin (width i) → Fin (width i) → Bool → ZMod 10009)
    (hr : ∀ i j k o, (↑(cell F i j k o),r i j k o) ∈ Special.clear both)
    (hs : ∀ i j k, table₁ (sample i j) * r i j k true + table₂ (sample i j) * r i j k false =
      matrix (width i) (block i) j k) : EntryData hn hR A := by
  refine data_of_raw hb F r ?_ hs
  intro i j k o
  rw [raw_cell]
  exact hr i j k o

end Polygon.Hexagon.Physical

