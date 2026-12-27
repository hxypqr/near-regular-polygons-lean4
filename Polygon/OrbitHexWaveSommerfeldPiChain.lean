import Polygon.OrbitHexWaveSommerfeldPiThread
import Polygon.OrbitHexWaveSommerfeldPiDensity

/-! Independent frequency and spatial variables for an entire route. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open MeasureTheory Filter Set

variable {α : Type} {n : ℕ} {J K : α → FrequencyKernel}

def atBand (J K : α → FrequencyKernel) (w : Fin (n+1) → α) (i : Fin (n+1)) :
    FrequencyKernel :=
  Fin.lastCases (K (w (Fin.last n))) (fun j => J (w j.castSucc)) i

lemma atBand_absolute (hJ : ∀ i, Absolute (J i)) (hK : ∀ i, Absolute (K i))
    (w : Fin (n+1) → α) (i : Fin (n+1)) : Absolute (atBand J K w i) := by
  cases i using Fin.lastCases
  · rw [atBand,Fin.lastCases_last]; exact hK _
  · rw [atBand,Fin.lastCases_castSucc]; exact hJ _

lemma atBand_average (J K : α → FrequencyKernel) (w : Fin (n+1) → α) :
    (fun i => averageKernel (atBand J K w i)) =
      atStep (fun i => averageKernel (J i)) (fun i => averageKernel (K i)) w := by
  ext1 i
  cases i using Fin.lastCases
  · simp only [atBand,atStep,Fin.lastCases_last]
  · simp only [atBand,atStep,Fin.lastCases_castSucc]

theorem loop_pi (hJ : ∀ i, Absolute (J i)) (hK : ∀ i, Absolute (K i))
    (w : Fin (n+1) → α) :
    loop (fun i => averageKernel (J i)) (fun i => averageKernel (K i)) n w =
      ∫ X, ∫ P, frequencyProduct (atBand J K w) X P := by
  rw [loop_integral (fun i => (hJ i).controlled) (fun i => (hK i).controlled)]
  simp_rw [frequency_average,atBand_average]

theorem loop_pi_swap (hJ : ∀ i, Absolute (J i)) (hK : ∀ i, Absolute (K i))
    (w : Fin (n+1) → α) :
    loop (fun i => averageKernel (J i)) (fun i => averageKernel (K i)) n w =
      ∫ P, ∫ X, frequencyProduct (atBand J K w) X P := by
  rw [loop_pi hJ hK]
  exact integral_integral_swap (frequencyProduct_integrable (atBand_absolute hJ hK w))

end Polygon.Hexagon.Packet.Spectral.Window
