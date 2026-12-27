import Polygon.OrbitShearAlignTwist
import Polygon.OrbitShearAlignGrid

/-! # Physical grid alignment for an arbitrary surviving cyclic order -/
noncomputable section
namespace Polygon.Transfer.Shear.Order
open OrbitMark OrbitMark.Closing Finset Real
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {F : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}
    {w w' : Fin k → ℝ} {T U : Finset (Fin m)} {E E' : Finset (Fin m × Fin m)}
    {o o' : Fin m → ℕ} {z : Fin m} {u : ℝ} {hn : 3 ≤ n}

def gridParams (U T : Finset (Fin m)) (o' o : Fin m → ℕ)
    (choice : Fin d → Mirror.Site n → ℤ) (u : ℝ) (i : Fin m) : ℝ :=
  if i ∈ U then gridAngle choice u 0 (o' i)
  else if i ∈ T then gridAngle choice u 1 (o i) else tau n u

variable (choice : Fin d → Mirror.Site n → ℤ)

omit [NeZero n] in
lemma grid_left (i : Fin m) (h : i ∈ U) :
    gridParams U T o' o choice u i = gridAngle choice u 0 (o' i) := by
  rw [gridParams,if_pos h]

omit [NeZero n] in
lemma grid_right (hd : Disjoint U T) (i : Fin m) (h : i ∈ T) :
    gridParams U T o' o choice u i = gridAngle choice u 1 (o i) := by
  rw [gridParams,if_neg (disjoint_right.mp hd h),if_pos h]

omit [NeZero n] in
lemma grid_last (hz : z ∉ U ∪ T) : gridParams U T o' o choice u z = tau n u := by
  simp only [mem_union,not_or] at hz
  rw [gridParams,if_neg hz.1,if_neg hz.2]

lemma grid_locked (hd : Disjoint U T) (hz : z ∉ U ∪ T) (o' o : Fin m → ℕ) (u : ℝ) :
    let p := gridParams U T o' o choice u
    Locked n U o' u p ∧ Locked n T o (u+1) p ∧ Lift n (units n (p z)) (u+M n+3/2) := by
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i hi
    rw [grid_left choice i hi,gridAngle]
    simpa using depthAngle_lift (n:=n) u 0 (gridShift choice 0) (o' i)
  · intro i hi
    rw [grid_right choice hd i hi,gridAngle]
    simpa using depthAngle_lift (n:=n) u 1 (gridShift choice 1) (o i)
  · rw [grid_last choice hz]
    have h : (n:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
    refine ⟨0,?_⟩
    rw [tau,units,mul_div_cancel_left₀ _ (by positivity)]
    simp

/-- The exact alignment field of `TwistCatalog` with the explicit
specialization. Its only remaining covector input, apart from individual
straight-strip calculations, is the single measured closing chord. -/
theorem StringOf.physical_alignment
    (J : StringOf F D (2*(d*n)) U o' E' w') (H : StringOf F D (2*(d*n)) T o E w)
    (h₅ : 5 ≤ n) (hl : 2*(d*n)+2 < r) (hd : Disjoint U T)
    (hz : z ∉ U ∪ T) (hall : insert z (U ∪ T) = Finset.univ) (hc : (F z).chord = true)
    (hg : ∀ i, (D i).legal F) (hu : Mirror.Generic u)
    (hs : ∀ i ∈ U ∪ T, (F i).Strip hn) {B : Physical n} {b : ℝ}
    (hb : ∀ x, closingForm (F z) (tau n u) x = B.variation b u x) :
    let p := gridParams U T o' o choice u
    ∀ i, surviving D (w' * w) z U i → ∃ P : Placement n, ∀ g, P.Align g →
      ∀ x, (D i).varied F p (specialized F p) x = B.target hn b u choice (action n g⁻¹ x) := by
  obtain ⟨hU,hT,_⟩ := grid_locked choice hd hz o' o u
  have div : n ∣ 2*(d*n) := dvd_mul_of_dvd_right (dvd_mul_left n d) 2
  dsimp only
  apply J.twist_alignment H h₅ hl hl div div hd hz hall hc hg hu hU hT hs
    (grid_left choice) (grid_right choice hd)
  intro y
  rw [grid_last choice hz,hb,grid_target]

end Polygon.Transfer.Shear.Order

