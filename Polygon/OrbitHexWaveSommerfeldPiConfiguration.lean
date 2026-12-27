import Polygon.OrbitHexWaveSommerfeldPiFactor
import Polygon.OrbitWordParamConeOffIntegral

/-! A moving polygon supplies actual configurations of independent
spatial and frequency variables. The amplitude has a uniform L¹
bound independent of h, of the moving body, and of the angle values. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Cone
variable {N n : ℕ} [NeZero N]

abbrev CycleSpace (n : ℕ) := (Fin (n+1) → Plane) × (Fin (n+1) → ℝ)

def Layout.configuration (A : Layout N) (K : Body) (p : space N)
    (C D : Cutoff) (t : ℝ) (w : Fin (n+1) → Fin A.count) :
    Slab.Configuration (Fin (n+1)) (CycleSpace n) where
  δ i := Tail.Fan.delta p (A.edge (w i))
  T _ := t
  f z := z.2
  x z i := centerFrame p (A.edge (w i)) (z.1 (previous i))
  y z i := centerFrame p (A.edge (w i)) (z.1 i)
  amplitude z := (univ.pi (fun _ : Fin (n+1) => interior K.pts)).indicator
    (A.spatialWeight w) z.1 * frequencyWeight C D z.2

theorem Layout.configuration_eq (A : Layout N) (K : Body) (p : space N)
    (W : Slab) (C D : Cutoff) (h t : ℝ) (w : Fin (n+1) → Fin A.count)
    (z : CycleSpace n) :
    (A.configuration K p C D t w).density (fun _ => W) h z =
      frequencyProduct (atBand (A.density K p W D h t) (A.density K p W C h t) w) (shiftSites z.1) z.2 := by
  rw [Layout.density_factor]
  by_cases hs : z.1 ∈ univ.pi (fun _ : Fin (n+1) => interior K.pts)
  · simp only [Slab.Configuration.density,configuration,indicator_of_mem hs,Slab.normalized,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
      Complex.ofReal_inv,Layout.plain]
    ring
  simp [Slab.Configuration.density,configuration,hs]

omit [NeZero N] in
lemma Layout.spatialWeight_integrable {A : Layout N} (S : A.Smooth)
    (w : Fin (n+1) → Fin A.count) : Integrable (A.spatialWeight w) := by
  exact Integrable.fintype_prod (f:=fun i => (A.m (w i)).f) (μ:=fun _ => volume)
    (fun i => (S.smooth (w i)).continuous.integrable_of_hasCompactSupport (S.support _))

lemma frequencyWeight_integrable (C D : Cutoff) :
    Integrable (frequencyWeight (n:=n) C D) := by
  refine Integrable.fintype_prod (f:=fun i p => ((frequencyCut (n:=n) C D i).chi 3 p:ℂ))
    (μ:=fun _ => volume) (fun i => ?_)
  have hc : HasCompactSupport ((frequencyCut (n:=n) C D i).chi 3) :=
    (frequencyCut C D i).band.compact.mul_right
  exact (Complex.continuous_ofReal.comp (Region.density_chi_cont _)).integrable_of_hasCompactSupport
    (hc.comp_left (show (↑(0:ℝ):ℂ) = 0 by simp))

theorem Layout.amplitude_bound {A : Layout N} (S : A.Smooth)
    (C D : Cutoff) (w : Fin (n+1) → Fin A.count) :
    ∃ M : ℝ, ∀ K p t,
      Integrable (A.configuration K p C D t w).amplitude ∧
      (∫ z, ‖(A.configuration K p C D t w).amplitude z‖) ≤ M := by
  have hs := Layout.spatialWeight_integrable S w
  have hf := frequencyWeight_integrable (n:=n) C D
  have hj := (hs.mul_prod hf).norm
  refine ⟨∫ z : CycleSpace n, ‖A.spatialWeight w z.1 * frequencyWeight C D z.2‖,fun K p t => ?_⟩
  have hu : MeasurableSet (univ.pi (fun _ : Fin (n+1) => interior K.pts)) :=
    MeasurableSet.univ_pi fun _ => isOpen_interior.measurableSet
  have hi : Integrable (A.configuration K p C D t w).amplitude :=
    (hs.indicator hu).mul_prod hf
  refine ⟨hi,integral_mono hi.norm hj ?_⟩
  intro z
  by_cases h : z.1 ∈ univ.pi (fun _ : Fin (n+1) => interior K.pts)
  · simp [configuration,h]
  simp [configuration,h]
  positivity

end Polygon.Transfer.NormalForm.Sectors
