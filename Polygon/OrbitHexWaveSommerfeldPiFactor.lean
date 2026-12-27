import Polygon.OrbitHexWaveSommerfeldPiRotate

/-! Factor the independent frequency cutoffs, the spatial masks,
and the unweighted physical propagators in the actual cyclic integral. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N]

def frequencyCut (C D : Cutoff) (i : Fin (n+1)) : Cutoff :=
  Fin.lastCases C (fun _ => D) i

def frequencyWeight (C D : Cutoff) (Q : Fin (n+1) → ℝ) : ℂ :=
  ∏ i, ((frequencyCut C D i).chi 3 (Q i) : ℂ)

def Layout.spatialWeight (A : Layout N) (w : Fin (n+1) → Fin A.count)
    (X : Fin (n+1) → Plane) : ℂ :=
  ∏ i, (A.m (w i)).f (X i)

def Layout.plain (A : Layout N) (p : space N) (W : Slab) (h t : ℝ)
    (w : Fin (n+1) → Fin A.count) (X : Fin (n+1) → Plane) (Q : Fin (n+1) → ℝ) : ℂ :=
  ∏ i, (W.test h (Q i) t).weakKernel (Tail.Fan.delta p (A.edge (w i)))
    (centerFrame p (A.edge (w i)) (X (previous i)))
    (centerFrame p (A.edge (w i)) (X i))

lemma Layout.band_step (A : Layout N) (K : Body) (p : space N) (W : Slab)
    (C D : Cutoff) (h t : ℝ) (w : Fin (n+1) → Fin A.count) (i : Fin (n+1)) :
    atBand (A.density K p W D h t) (A.density K p W C h t) w i =
      A.density K p W (frequencyCut C D i) h t (w i) := by
  cases i using Fin.lastCases
  · rw [atBand,frequencyCut,Fin.lastCases_last,Fin.lastCases_last]
  · rw [atBand,frequencyCut,Fin.lastCases_castSucc,Fin.lastCases_castSucc]

theorem Layout.density_factor (A : Layout N) (K : Body) (p : space N) (W : Slab)
    (C D : Cutoff) (h t : ℝ) (w : Fin (n+1) → Fin A.count)
    (X : Fin (n+1) → Plane) (Q : Fin (n+1) → ℝ) :
    frequencyProduct (atBand (A.density K p W D h t) (A.density K p W C h t) w) (shiftSites X) Q =
      (univ.pi (fun _ : Fin (n+1) => interior K.pts)).indicator
        (fun Y => (↑((2*π*h)⁻¹) : ℂ)^(n+1) * frequencyWeight C D Q *
          A.spatialWeight w Y * A.plain p W h t w Y Q) X := by
  by_cases hs : ∀ i, X i ∈ interior K.pts
  · rw [indicator_of_mem (show X ∈ univ.pi (fun _ : Fin (n+1) => interior K.pts)
      from fun i _ => hs i)]
    simp only [frequencyProduct,band_step,density,Region.slabDensity,shiftSites,previous_next,indicator_of_mem (hs _),
      Region.waveDensity,Complex.real_smul,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_fin,frequencyWeight,spatialWeight,plain]
    ring
  · have hx : X ∉ univ.pi (fun _ : Fin (n+1) => interior K.pts) :=
      fun e => hs (fun i => e i (mem_univ _))
    rw [indicator_of_notMem hx,frequencyProduct]
    obtain ⟨i,hi⟩ := not_forall.mp hs
    have hz : shiftSites X (i+1) ∉ interior K.pts := by simpa only [shiftSites,previous_next] using hi
    exact Finset.prod_eq_zero (Finset.mem_univ (i+1)) (by rw [band_step,density,
      Region.slabDensity,indicator_of_notMem hz])

end Polygon.Transfer.NormalForm.Sectors
