import Polygon.OrbitEscapeClockUnique

/-! # Reflection copies of aligned sheets on a common axis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Shear.Billiard.Angular CornerPlan Mesh Metric
open scoped Classical ContDiff Fin.CommRing
variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {L₀ : ℝ} {P : Subdivision hn hR L₀} {Y : Mesh P} {Z : Slab}
    {S : Window.Schedule (P.n+1)} {w : Y.SlotWord S}
    {X : Fin (S.degree+1) → Plane} {m : Fin (S.degree+1) → Option (Fin n)}
    {J U V : Finset (Fin (S.degree+1))} {l : Fin (S.degree+1) → Beam.Image}

namespace Clock
variable {k : ℕ}

def toggles (m : Fin (k+1) → Option (Fin n)) (l l' : Fin (k+1) → Beam.Image)
    (a : Fin (k+1)) : ℕ → Prop
  | 0 => False
  | d+1 =>
    let j := a + ↑(d+1)
    m j ≠ none ∧ ((if toggles m l l' a d then (-1:ℂ) else 1) * Beam.sign (l j) ≠ Beam.sign (l' j))

def chosen (m : Fin (k+1) → Option (Fin n)) (l l' : Fin (k+1) → Beam.Image) (a : Fin (k+1)) :
    ↥(Seam.seams m).powerset :=
  ⟨(Seam.seams m).filter fun j => toggles m l l' a (j-a).val,
   Finset.mem_powerset.mpr (Finset.filter_subset ..)⟩

variable {l' : Fin (S.degree+1) → Beam.Image}

lemma token_eq (a : Fin (S.degree+1)) (d : ℕ) (hd : d < S.degree+1) :
    token (chosen m l l' a).val (a+↑d) = (if toggles m l l' a d then (-1:ℂ) else 1) := by
  have he : toggles m l l' a d → m (a+↑d) ≠ none := by
    cases d with
    | zero => simp [toggles]
    | succ d => rw [toggles];exact And.left
  simp [token,chosen,Seam.seams,Fin.val_natCast,Nat.mod_eq_of_lt hd,and_iff_right_of_imp he]

lemma sign_rule {x y z : ℂ} (hx : x = -1 ∨ x = 1) (hy : y = -1 ∨ y = 1)
    (hz : z = -1 ∨ z = 1) : x * (@ite ℂ (x * y ≠ z) (Classical.propDecidable _) (-1) 1) * y = z := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> rcases hz with rfl|rfl <;> norm_num

lemma sign_at (a : Fin (S.degree+1))
    (A : Change Y S w X J m (chosen m l l' a).val)
    (d : ℕ) (hd : d+1 < S.degree+1) :
    let j := a+↑(d+1)
    m j ≠ none → (A.label l j).1 = (l' j).1 := by
  intro j hj
  have hp : previous j = a+↑d := by rw [previous_sub];simp [j,←add_assoc]
  have hs : Beam.sign (A.label l j) = Beam.sign (l' j) := by
    rw [Change.label,A.sign,hp,token_eq a d (by omega)]
    have ht := token_eq (m:=m) (l:=l) (l':=l') a (d+1) hd
    rw [toggles] at ht
    change token _ j = (@ite ℂ (m j ≠ none ∧ _) (Classical.propDecidable _) (-1) 1) at ht
    rw [ht, and_iff_right hj]
    apply sign_rule <;> first | unfold Beam.sign;split <;> simp | split <;> simp
  unfold Beam.sign at hs
  split_ifs at hs <;> norm_num at hs <;> simp_all

end Clock

end Polygon.Transfer.NormalForm.Sectors.Unfold
