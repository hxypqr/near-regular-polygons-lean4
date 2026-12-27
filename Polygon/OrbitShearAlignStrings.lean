import Polygon.OrbitShearAlignFrame
import Polygon.OrbitShearAlignChord
import Polygon.OrbitBandReindex

/-! # The two surviving strings in the frame of the closing chord -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open Finset OrbitMark
variable {n m r k l l' : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {o o' : Fin m → ℕ} {z : Fin m}

/-- After normalizing the chord, the first string follows the edges
`0,1,…,l'`, the second `1,2,…,l+1`, or both are traversed backwards. -/
theorem StringOf.reference_runs (J : StringOf F D l' U o' E' w') (H : StringOf F D l T o E w)
    (h₅ : 5 ≤ n) (hl : l+2 < r) (hl' : l'+2 < r)
    (dl : n ∣ l) (dl' : n ∣ l') (hd : Disjoint U T)
    (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (i : Fin k) (hi : surviving D (w' * w) z U i) (hg : (D i).legal F) :
    ∃ a c, (D i).Run F ((D i).chordFrame F z) ((D i).rev z) U o' l' 0 a ∧
      (D i).Run F ((D i).chordFrame F z) ((D i).rev z) T o l 1 c := by
  have hi₁ : w' i ≠ 0 := left_ne_zero_of_mul hi.1
  have hi₂ : w i ≠ 0 := right_ne_zero_of_mul hi.1
  have h₁ := J.aligned (by omega) i hi₁
  have h₂ := H.aligned (by omega) i hi₂
  obtain ⟨a,b,hs,du⟩ := J.depth (by omega) i hi₁
  obtain ⟨c,e,ht,dt⟩ := H.depth (by omega) i hi₂
  obtain ⟨sc,sz⟩ := hg.orientation h₅ hd hz hall hc
    (J.net (by omega) dl' i hi₁ hs.left) (H.net (by omega) dl i hi₂ ht.left)
  let g := (D i).chordFrame F z
  have sa := (D i).chord_sign F sz
  have sd (j : Fin m) (hj : j ∈ U) : xor (mirrorFlag g) ((D i).cyclic.sign j) = (D i).rev z := by
    rw [h₁.sign _ hj _ hs.left]
    exact sa
  have st (j : Fin m) (hj : j ∈ T) : xor (mirrorFlag g) ((D i).cyclic.sign j) = (D i).rev z := by
    rw [h₂.sign _ hj _ ht.left,← sc]
    exact sa
  suffices ((D i).beginV F g a = 0 + if (D i).rev z then 1 else 0) ∧
      ((D i).beginV F g c = 1 + if (D i).rev z then 1 else 0) from
    ⟨a,c,⟨J.size,by omega,⟨b,hs⟩,du,J.side,sd,this.1⟩,
      ⟨H.size,by omega,⟨e,ht⟩,dt,H.side,st,this.2⟩⟩
  have hf : (D i).endV F g z = if (D i).rev z then 2 else 0 := (D i).chord_finish F hc
  have hδ := hi.2
  rcases hs.traversal ht hd hz hall hl' hl with ⟨h,k₁,_⟩ | ⟨h,k₁,_⟩
  · have hv : (D i).rev z = false := by simpa [sense,h,hs.left] using hδ
    have hω := hs.final_vertex (by omega) hg J.side (fun j hj => h₁.sign j hj a hs.left) g dl'
    rw [sd a hs.left] at hω
    rw [← hg.join_vertex g k₁,hω,← hg.join_vertex g h,hf,hv]
    simp [jump]
  · have hv : (D i).rev z = true := by
      simpa [sense,h,Finset.disjoint_right.mp hd ht.left] using hδ
    have hω := ht.final_vertex (by omega) hg H.side (fun j hj => h₂.sign j hj c ht.left) g dl
    rw [st c ht.left] at hω
    rw [← hg.join_vertex g k₁,hω,← hg.join_vertex g h,hf,hv]
    norm_num [jump]

end Polygon.Transfer.Shear.Order

