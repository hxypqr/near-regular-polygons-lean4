import Polygon.OrbitHexWaveSommerfeldPiCycle

/-! Contraction and closure agree with integration against the
product measure on the independent sites of the polygonal path. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open MeasureTheory Filter Set

variable {α : Type} {n : ℕ} {J K : α → SpatialKernel}

lemma atStep_ctrl (hJ : ∀ i, Controlled (J i)) (hK : ∀ i, Controlled (K i))
    (w : Fin (n+1) → α) (i : Fin (n+1)) : Controlled (atStep J K w i) := by
  cases i using Fin.lastCases
  · rw [atStep,Fin.lastCases_last]; exact hK _
  · rw [atStep,Fin.lastCases_castSucc]; exact hJ _

lemma atStep_head (J K : α → SpatialKernel) (w : Fin (n+2) → α) :
    atStep J K w 0 = J (w 0) := by
  change atStep J K w (Fin.castSucc (0 : Fin (n+1))) = _
  rw [atStep,Fin.lastCases_castSucc]
  rfl

lemma atStep_tail (J K : α → SpatialKernel) (w : Fin (n+2) → α) :
    Fin.tail (atStep J K w) = atStep J K (Fin.tail w) := by
  ext1 i
  cases i using Fin.lastCases with
  | last =>
    change atStep J K w (Fin.last (n+1)) = _
    rw [atStep,atStep,Fin.lastCases_last,Fin.lastCases_last]
    rfl
  | cast i =>
    change atStep J K w i.succ.castSucc = _
    rw [atStep,atStep,Fin.lastCases_castSucc,Fin.lastCases_castSucc]
    rfl

theorem thread_integral (hJ : ∀ i, Controlled (J i)) (hK : ∀ i, Controlled (K i))
    (n : ℕ) (w : Fin (n+1) → α) (x z : Plane) :
    thread J K n w x z = ∫ X, openPath (atStep J K w) x z X := by
  induction n generalizing x with
  | zero =>
    have he (X : Fin 0 → Plane) : openPath (atStep J K w) x z X = K (w 0) x z := by
      rw [openPath,Fin.prod_univ_one,Fin.cons_zero]
      change atStep J K w (Fin.last 0) x (Fin.snoc (α:=fun _ => Plane) X z (Fin.last 0)) = _
      rw [atStep,Fin.lastCases_last,Fin.snoc_last]
      rfl
    have hvol : volume (univ : Set (Fin 0 → Plane)) = 1 := by
      change Measure.pi (fun _ : Fin 0 => (volume : Measure Plane)) univ = 1
      simp
    simp [he,thread,measureReal_def,hvol]
  | succ n ih =>
    rw [pi_cons (openPath_integrable (atStep_ctrl hJ hK w) x z),thread,contract]
    simp_rw [openPath_cons,atStep_head,atStep_tail,integral_const_mul,ih]

theorem loop_integral (hJ : ∀ i, Controlled (J i)) (hK : ∀ i, Controlled (K i))
    (n : ℕ) (w : Fin (n+1) → α) :
    loop J K n w = ∫ X, closedPath (atStep J K w) X := by
  rw [loop,pi_cons (closedPath_integrable (atStep_ctrl hJ hK w))]
  simp_rw [closedPath_cons,thread_integral hJ hK]

end Polygon.Hexagon.Packet.Spectral.Window
