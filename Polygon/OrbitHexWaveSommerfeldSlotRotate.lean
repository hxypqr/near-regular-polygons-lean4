import Polygon.OrbitHexWaveSommerfeldSlotLoop

/-! The starting site of a heterogeneous cycle may be shifted by any
number of steps. Both the trace basis and the starting index can change. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open MeasureTheory Tail

variable {n : ℕ} {α ι κ : Type} {J : α → SpatialKernel} {T : α → Operators Ambient}

lemma path_shift (F : Fin (n+1) → SpatialKernel) (a : Fin (n+1)) :
    (∫ X, closedPath (fun i => F (i+a)) X) = ∫ X, closedPath F X := by
  let e := Equiv.addRight a
  let g := MeasurableEquiv.piCongrLeft (fun _ : Fin (n+1) => Plane) e
  have he (X : Fin (n+1) → Plane) (i : Fin (n+1)) : g X (i+a) = X i := by
    change g X (e i) = X i
    unfold g
    rw [MeasurableEquiv.piCongrLeft_apply_apply]
  have hp (X : Fin (n+1) → Plane) :
      closedPath (fun i => F (i+a)) X = closedPath F (g X) := by
    unfold closedPath
    refine Fintype.prod_equiv e _ _ fun i => ?_
    change _ = F (i+a) (g X (i+a)) (g X (i+a+1))
    rw [he,add_right_comm i a,he]
  simp_rw [hp]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin (n+1) => Plane) e).integral_comp'
    (closedPath F)

theorem loop_shift (hJ : ∀ i, Controlled (J i)) (w : Fin (n+1) → α) (a : Fin (n+1)) :
    loop J J n (fun i => w (i+a)) = loop J J n w := by
  have hu (v : Fin (n+1) → α) : atStep J J v = (fun i => J (v i)) := by
    ext1 i
    cases i using Fin.lastCases
    · rw [atStep,Fin.lastCases_last]
    · rw [atStep,Fin.lastCases_castSucc]
  rw [loop_integral hJ hJ,loop_integral hJ hJ,hu,hu]
  exact path_shift (fun i => J (w i)) a

theorem Kernels.rotate (H : Kernels T J) (hn : 1 ≤ n) (b : HilbertBasis ι ℂ Ambient)
    (c : HilbertBasis κ ℂ Ambient) (w : Fin (n+1) → α) (a : Fin (n+1)) :
    spatialTrace b (chain T T n (fun i => w (i+a))) = spatialTrace c (chain T T n w) := by
  rw [H.trace H b hn,H.trace H c hn]
  exact loop_shift (fun i => (H i).1) w a

end Polygon.Hexagon.Packet.Spectral.Window

