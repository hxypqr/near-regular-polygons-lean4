import Polygon.OrbitBandRows
import Polygon.OrbitShearFamily
import Polygon.OrbitWordParamPhysical

/-! # Extending the physical wave windows to the angular domain

An ordered list of placements is fixed. At the isolated integer twists
the circuits, their lengths, signs and first variations are geometric.
The conclusion applies at every regular collection of real angles.
-/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Real OrbitMark
variable {n m r k : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m))

def LocalTrace (hn : 3 ≤ n) (hR : Regular n R) (h₅ : 5 ≤ n) (hr : 3 ≤ r)
    (hk : 0 < k) (h : ∀ j, (D j).legal F) :=
  ∀ (S : Selection n A (Fin m)) (hf : S.F = F), ∃ b : Cutoff, Hexagon.Packet.Away b ∧
    NormalForm.PhysicalWindows hn hR b (family D S h₅ hr hk (by rw [hf]; exact h))

variable {F D} {h₅ : 5 ≤ n} {hr : 3 ≤ r} {hk : 0 < k} {h : ∀ j, (D j).legal F}

theorem LocalTrace.band (H : LocalTrace F D hn hR h₅ hr hk h)
    (h₆ : n ≠ 6) (M : ∀ i, (F i).Motion) (d : ℕ)
    (q : Fin m → ℝ) (hq : RegularAt F D q) :
    BandProof hn hR d (expression D F d q) := by
  let i₀ := (D ⟨0,hk⟩).lab 0
  let G : ℕ → Label n A := fun i => if hi : i < m then F ⟨i,hi⟩ else F i₀
  have he : (fun i : Fin m => G i.val) = F := funext fun i => by simp [G,i.isLt]
  refine continuation F D h₅ h₆ (G := G) ?_ q hq
  intro p hp _
  have hl : ∀ j, (D j).legal (fun i => G i.val) := by rw [he]; exact h
  have hm : ∀ i : Fin m, (G i.val).Motion := by
    intro i
    exact (congrArg Label.Motion (congrFun he i)).mpr (M i)
  rw [← he]
  apply hp.physical_family h₅ hr hk D hl hm
  intro S hf
  obtain ⟨b,hb,hs⟩ := H S (hf.trans he)
  exact ⟨b,hb,hs.approximation hb⟩

end Polygon.Transfer.Shear.Order

