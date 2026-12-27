import Polygon.OrbitShearPieces
import Polygon.OrbitShearTargets
import Polygon.OrbitWordCover

/-! A last twist can be chosen after any finite prefix. Its bad set
includes every allowed straight competitor, but need not include
vertex-free periods. Those are excluded by the sum argument. -/

noncomputable section
namespace Polygon.Transfer.Shear
open Real OrbitMark Unfolding Filter
open Compression (Target)
variable {n b r : ℕ} [NeZero n] [NeZero r]

def InteriorEnds (p : Leg n) : Prop :=
  InnerProductGeometry.angle (side p.start) (outgoing p) ∈ Set.Ioo 0 (wedge n) ∧
  InnerProductGeometry.angle (side p.finish) (incoming p) ∈ Set.Ioo 0 (wedge n)

lemma prev_ne (hr : 3 ≤ r) (j : Fin r) : j-1 ≠ j := by
  intro he
  have h : (1:Fin r) = 0 := sub_eq_self.mp he
  have hh := congrArg Fin.val h
  rw [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (by omega : 1 < r)] at hh
  omega

/-- Both sheet choices are strict on the physical circuit, including
any permutation or reversal which still joins endpoints. -/
def circuit (hn : 5 ≤ n) (hr : 3 ≤ r) (p : Fin r → Leg n)
    (hj : ∀ i, (p (i-1)).finish = (p i).start)
    (hw : ∀ i, InteriorEnds (p i)) (hd : Distinct n (fun i => (p i).length 0)) :
    Circuit n r where
  legs := p
  joins := hj
  strict i := strict_joint hn (p (i-1)) (p i) (p i).start
    (by rw [← hj i]; exact (hw (i-1)).2) (hw i).1 (hd (prev_ne hr i))

variable {chord : Bool}

def SingleCopy (copy : Leg n → Prop) (p : Piece n) := p.rest = [] ∧ copy p.start

def Frames (U : Target n) (allowed : Piece n → Prop) (copy : ℕ → Leg n → Prop) :=
  Compression.WordData U Piece.len (fun p => ¬allowed p) (fun k => SingleCopy (copy k))

/-- Given the cylinder frame reduction, each extension of a finite
prefix has unboundedly many choices, all multiples of 2n. -/
theorem extensions (hn : 5 ≤ n) (hne : n ≠ 6)
    {U : Target n} (h : Matches chord b U)
    {allowed : Piece n → Prop} {copy : ℕ → Leg n → Prop} (hf : Frames U allowed copy)
    (p : ℕ → Leg n)
    (hp : ∀ a : ℕ, 0 < a → (p a).length 0 ^ 2 = X n chord b ^ 2 + outerY n chord a b ^ 2)
    (S : Finset ℝ) :
    ∃ᶠ a in atTop, (∀ Q ∈ S, ¬∃ c : ground n, (p a).length 0 ^ 2 = Q*c.val^2) ∧
      ∀ w, allowed w → w.len = (p a).length 0 → SingleCopy (copy (2*n*a)) w := by
  apply frequently_atTop.mpr
  intro N
  have hn' : 0 < 2*n := by omega
  obtain ⟨k,hk,⟨a,rfl⟩,hs,hp'⟩ := Compression.isolate_of_words hn hne U _ _ _ hf S
    (2*n*N) (2*n) hn'
  have ha : N < a := lt_of_mul_lt_mul_left' hk
  have he := (hp a (by omega)).trans (h.value a).symm
  refine ⟨a,ha.le,?_,?_⟩
  · rw [he]
    exact hs
  intro w hw hl
  apply hp' w (not_not.mpr hw)
  rw [hl,he]

end Polygon.Transfer.Shear
