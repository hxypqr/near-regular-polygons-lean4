import Polygon.OrbitBandOrientation
import Polygon.OrbitBandFinalAvoid

/-! # The actual moment for the last two residue limits -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Filter Topology Module Real Wave OrbitMark OrbitMark.Closing
variable {n m r k l l' d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {o o' : Fin m → ℕ} {z : Fin m} {p : Fin m → ℝ} {u : ℝ}

def approachWeight (D : Fin k → Order n r (Fin m)) (w : Fin k → ℝ)
    (U : Finset (Fin m)) (z : Fin m) (u t s : ℝ) (i : Fin k) :=
  if w i = 0 then 0 else
    triple n u (u+1+s) (u+M n+3/2+t) (offset ((D i).sense z U))

theorem StringOf.approach (J : StringOf F D l' U o' E' w') (H : StringOf F D l T o E w)
    (h₅ : 5 ≤ n) (hr : 4 ≤ r) (hl : l+2 < r) (hl' : l'+2 < r)
    (dl : n ∣ l) (dl' : n ∣ l') (hd : Disjoint U T)
    (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (hg : ∀ i, (D i).legal F) (hu : Mirror.Generic u)
    (h₁ : Locked n U o' u p) (h₂ : Locked n T o (u+1) p)
    (h₃ : Lift n (units n (p z)) (u+M n+3/2))
    (hw : Double hn hR F D (w' * w) (E' ∪ E) d U o' T o) :
    ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ᶠ s in 𝓝[≠] (0:ℝ),
      BandProof hn hR d (moment (approachWeight D (w' * w) U z u t s)
        (fun i => (D i).covector F (sweep n p T z t s)) d) := by
  have hp := final_regular hu hall h₁ h₂ h₃
  have hzu : z ∉ U := fun h => hz (Finset.mem_union_left _ h)
  have hzt : z ∉ T := fun h => hz (Finset.mem_union_right _ h)
  filter_upwards [last_avoid (F := F) (D := D) h₅ hr hall hp] with t ht
  filter_upwards [ht,next_generic hu] with s hs hv
  have hq := h₁.freeze hd hzu t s
  have hq' := h₂.move hzt t s
  have hz' : Lift n (units n (sweep n p T z t s z)) (u+M n+3/2+t) := by
    simpa [sweep,slide,shift,hzt,units_step] using h₃.add t
  have hrow := hw _ _ hu hv _ hq hq' (by rwa [J.removed,H.removed])
  have hmask : approachWeight D (w' * w) U z u t s =
      masked D (fun i => (F i).chord) (w' * w) (E' ∪ E) (sweep n p T z t s) := by
    funext i
    unfold approachWeight
    split
    next h => simp [masked,h]
    next h =>
      exact (J.terminal H h₅ hr hl hl' dl dl' hd hz hall hc i h (hg i)
        _ _ _ _ hq hq' hz').symm
  rw [hmask]
  exact hrow

end Polygon.Transfer.Shear.Order

