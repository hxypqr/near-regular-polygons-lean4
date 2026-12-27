import Polygon.OrbitHexWaveSommerfeldPiPath

/-! The cyclic product as an integrable function of independent
spatial variables. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open MeasureTheory Filter Set

variable {n : ℕ} {F : Fin (n+1) → SpatialKernel}

def closedPath (F : Fin (n+1) → SpatialKernel) (Y : Fin (n+1) → Plane) : ℂ :=
  ∏ i, F i (Y i) (Y (i+1))

lemma closedPath_cons (F : Fin (n+1) → SpatialKernel) (x : Plane) (X : Fin n → Plane) :
    closedPath F (Fin.cons (α:=fun _ => Plane) x X) = openPath F x x X := by
  unfold closedPath openPath
  refine Finset.prod_congr rfl (fun i _ => ?_)
  cases i using Fin.lastCases with
  | last => rw [Fin.last_add_one,Fin.cons_zero,Fin.snoc_last]
  | cast i => rw [Fin.coeSucc_eq_succ,Fin.cons_succ,Fin.snoc_castSucc]

lemma closedPath_integrable (hF : ∀ i, Controlled (F i)) : Integrable (closedPath F) := by
  choose g h hg hh hb using fun i => (hF i).2
  let R (j : Fin (n+1)) (y : Plane) := g j y * h (j-1) y
  have hi : Integrable (fun X : Fin (n+1) → Plane => ∏ j, R j (X j)) :=
    Integrable.fintype_prod (f:=R) (μ:=fun _ => volume)
      (fun j => (hg j).integrable_mul (hh (j-1)))
  have hX (i : Fin (n+1)) : Measurable (fun X : Fin (n+1) → Plane => X i) := measurable_pi_apply _
  have hm : Measurable (closedPath F) :=
    Finset.measurable_prod _ fun i _ => (hF i).1.comp
      ((hX i).prodMk (hX (i+1)))
  refine hi.mono' hm.aestronglyMeasurable (Eventually.of_forall fun X => ?_)
  rw [closedPath,norm_prod]
  refine (Finset.prod_le_prod (fun _ _ => norm_nonneg _)
    (fun i _ => hb i (X i) (X (i+1)))).trans_eq ?_
  simp only [R,Finset.prod_mul_distrib]
  congr 1
  exact Fintype.prod_equiv (Equiv.addRight (1 : Fin (n+1))) _ _ (fun i => by simp)

end Polygon.Hexagon.Packet.Spectral.Window
