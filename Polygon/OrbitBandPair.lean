import Polygon.OrbitBandDouble
import Polygon.OrbitWordParamModels

/-! # From wave propagation on the isolated paths to two compressed strings -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing
variable {n m r k d l l' : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {offset off : Fin m → ℕ}

theorem StringOf.propagation (J : StringOf F D l' U off E' w')
    (H : StringOf F D l T offset E w)
    (h₅ : 5 ≤ n) (h₆ : n ≠ 6) (hr : 4 ≤ r) (hl : l+1 < r) (hl' : l'+1 < r)
    (hd : Disjoint U T) (hk : 0 < k) (h : ∀ i, (D i).legal F) (M : ∀ i, (F i).Motion)
    (hw : ∀ (S : Selection n A (Fin m)) (hf : S.F = F),
      ∃ (b : Cutoff) (hb : Hexagon.Packet.Away b),
        NormalForm.LocalPropagation hn hR hb
          (family D S h₅ (by omega) hk (by rw [hf];exact h))) (d : ℕ) :
    Double hn hR F D (w' * w) (E' ∪ E) d U off T offset := by
  have ht : LocalTrace F D hn hR h₅ (by omega) hk h := by
    intro S hf
    obtain ⟨b,hb,hs⟩ := hw S hf
    exact ⟨b,hb,hs.jets.physical⟩
  exact J.two H h₅ hr hl hl' hd (ht.band h₆ M d)

theorem Double.shifts (H : Double hn hR F D w E d U off T offset)
    {u v : ℝ} (hu : Mirror.Generic u) (hv : Mirror.Generic v)
    (p : Fin m → ℝ) (j : Fin m → ℤ)
    (h₁ : ∀ i ∈ U, units n (p i) = u + off i + j i * (2*M n))
    (h₂ : ∀ i ∈ T, units n (p i) = v + offset i + j i * (2*M n))
    (hp : Outside F D E p) :
    BandProof hn hR d (row F D w E d p) :=
  H u v hu hv p (fun i hi => ⟨j i,h₁ i hi⟩) (fun i hi => ⟨j i,h₂ i hi⟩) hp

end Polygon.Transfer.Shear.Order

