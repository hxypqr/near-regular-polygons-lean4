import Polygon.OrbitHexWaveSommerfeldTemporalPhysical

/-! The full word after integrating all independent frequencies and
its restriction to the shrinking interval in total duration. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone Temporal

variable {C D : Cutoff} {N n : ℕ} [NeZero N] {a : ℝ}
namespace Layout

def taper (A : Layout N) (K : Body) (w : Fin (n+1) → Fin A.count) (X : Fin (n+1) → Plane) :=
  (univ.pi (fun _ : Fin (n+1) => interior K.pts)).indicator (A.spatialWeight w) X

def transient (A : Layout N) (K : Body) (p : space N) (W : Slab)
    (hc : Away C) (hd : Away D) (h t : ℝ) (w : Fin (n+1) → Fin A.count)
    (X : Fin (n+1) → Plane) : ℂ :=
  A.taper K w X * localizedTime hc hd W (fun i => Tail.Fan.delta p (A.edge (w i)))
    (fun i => centerFrame p (A.edge (w i)) (X (previous i)))
    (fun i => centerFrame p (A.edge (w i)) (X i)) h t

def frequencyIntegral (A : Layout N) (K : Body) (p : space N) (W : Slab)
    (C D : Cutoff) (h t : ℝ) (w : Fin (n+1) → Fin A.count)
    (X : Fin (n+1) → Plane) : ℂ :=
  ∫ Q, frequencyProduct (atBand (A.density K p W D h t) (A.density K p W C h t) w)
    (shiftSites X) Q

theorem frequencyIntegral_eq (A : Layout N) (K : Body) (p : space N) (W : Slab)
    (C D : Cutoff) (h t : ℝ) (w : Fin (n+1) → Fin A.count)
    (X : Fin (n+1) → Plane) :
    A.frequencyIntegral K p W C D h t w X = A.taper K w X *
      ∏ i, Region.waveKernel W (frequencyCut C D i) h t (Tail.Fan.delta p (A.edge (w i))) id
        (centerFrame p (A.edge (w i)) (X (previous i)))
        (centerFrame p (A.edge (w i)) (X i)) := by
  rw [frequencyIntegral,frequency_average]
  simp only [closedPath,band_step,density,Region.slabDensity_average,shiftSites,previous_next]
  by_cases hs : ∀ i, X i ∈ interior K.pts
  · have hb : X ∈ univ.pi (fun _ : Fin (n+1) => interior K.pts) := fun i _ => hs i
    simp only [Region.slabKernel,indicator_of_mem (hs _),taper,indicator_of_mem hb,
      Finset.prod_mul_distrib,spatialWeight,Region.waveKernel,Region.waveDensity,id_eq]
    rw [mul_comm]
  have hx : X ∉ univ.pi (fun _ : Fin (n+1) => interior K.pts) := fun e => hs (fun i => e i (mem_univ _))
  rw [taper,indicator_of_notMem hx,zero_mul]
  obtain ⟨i,hi⟩ := not_forall.mp hs
  exact Finset.prod_eq_zero (Finset.mem_univ (i+1)) (by rw [Region.slabKernel,
    previous_next,indicator_of_notMem hi])

omit [NeZero N] in
lemma taper_le (A : Layout N) (K : Body) (w : Fin (n+1) → Fin A.count) (X : Fin (n+1) → Plane) :
    ‖A.taper K w X‖ ≤ ‖A.spatialWeight w X‖ := by
  by_cases hs : X ∈ univ.pi (fun _ : Fin (n+1) => interior K.pts) <;> simp [taper,hs]

theorem transient_error (A : Layout N) (W : Slab) (hc : Away C) (hd : Away D)
    (ha : 0 < a) (q : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (K : Body) (p : space N), A.safe p a →
      ∀ (h t : ℝ) (w : Fin (n+1) → Fin A.count) (X : Fin (n+1) → Plane), 0 < h → h ≤ 1 →
      ‖A.frequencyIntegral K p W C D h t w X - A.transient K p W hc hd h t w X‖ ≤
        ‖A.spatialWeight w X‖ * (M * h^q) := by
  obtain ⟨M,hM,hm⟩ := localizedTime_error (n:=n) hc hd W ha q
  refine ⟨M,hM,fun K p hs h t w X hh hu => ?_⟩
  rw [frequencyIntegral_eq,transient,← mul_sub,norm_mul]
  exact mul_le_mul (A.taper_le _ _ _)
    (hm (fun i => Tail.Fan.delta p (A.edge (w i))) (fun i => hs (w i)) _ _ h t hh hu)
    (norm_nonneg _) (norm_nonneg _)

end Layout
end Polygon.Transfer.NormalForm.Sectors
