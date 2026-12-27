import Polygon.OrbitHexWaveSommerfeldImage

/-! Measurability and absolute integrability for a path of pulses
whose individual sizes grow at most linearly in the frequency. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone

variable {N : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L}
variable (Y : Mesh P) (C D : Cutoff) (K : Body) (h : ℝ) (S : Window.Schedule (P.n+1))
    (w : Y.SlotWord S) (G : Pulse S)

theorem image_measurable (hm : ∀ j, Measurable (fun z : (Plane × Plane) × ℝ =>
    G j z.1.1 z.1.2 z.2)) : Measurable (Y.imageField C D K h S w G) := by
  have hu : MeasurableSet (univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)) :=
    MeasurableSet.univ_pi fun _ => isOpen_interior.measurableSet
  have hw : Measurable (Y.A.spatialWeight w) := Finset.measurable_prod _ fun i _ =>
    (Y.fine.smooth.smooth (w i)).continuous.measurable.comp (measurable_pi_apply _)
  have hf : Measurable (slotFrequency S C D) := Finset.measurable_prod _ fun i _ =>
    Complex.continuous_ofReal.measurable.comp ((Region.density_chi_cont _).measurable.comp
      (measurable_pi_apply _))
  have hx (i : Fin (S.degree+1)) : Measurable (fun z : CycleSpace S.degree => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  have hq (i : Fin (S.degree+1)) : Measurable (fun z : CycleSpace S.degree => z.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  exact ((((hw.indicator hu).comp measurable_fst).mul (hf.comp measurable_snd)).mul
    measurable_const).mul (Finset.measurable_prod _ (fun i _ =>
      (hm i).comp (((hx (previous i)).prodMk (hx i)).prodMk (hq i))))

theorem image_integrable
    (hm : ∀ j, Measurable (fun z : (Plane × Plane) × ℝ => G j z.1.1 z.1.2 z.2))
    (hb : ∀ j, ∃ M : ℝ, 0 ≤ M ∧ ∀ (x y : Plane) (q : ℝ), ‖G j x y q‖ ≤ M * (1+|q/h|)) :
    Integrable (Y.imageField C D K h S w G) := by
  choose M _ hM using hb
  let f (i : Fin (S.degree+1)) (q : ℝ) :=
    ‖(((S.label i).bandpass C D).chi 3 q:ℂ)‖ * (M i * (1+|q/h|))
  have hf : Integrable (fun Q : Fin (S.degree+1) → ℝ => ∏ i, f i (Q i)) := by
    refine Integrable.fintype_prod (f:=f) (μ:=fun _ => volume) (fun i => ?_)
    have hc : HasCompactSupport (((S.label i).bandpass C D).chi 3) :=
      ((S.label i).bandpass C D).band.compact.mul_right
    have hχ := Region.density_chi_cont ((S.label i).bandpass C D)
    refine Continuous.integrable_of_hasCompactSupport (by unfold f; fun_prop) ?_
    refine HasCompactSupport.intro hc.isCompact ?_
    intro q hq
    simp [f,image_eq_zero_of_notMem_tsupport hq]
  let d := ((↑(2*π*h):ℂ)⁻¹)^(S.degree+1)
  have hu : MeasurableSet (univ.pi (fun _ : Fin (S.degree+1) => interior K.pts)) :=
    MeasurableSet.univ_pi fun _ => isOpen_interior.measurableSet
  have hs := ((Layout.spatialWeight_integrable Y.fine.smooth w).indicator hu).norm
  have hi := (hs.mul_prod hf).mul_const ‖d‖
  refine hi.mono' (Y.image_measurable C D K h S w G hm).aestronglyMeasurable ?_
  filter_upwards with z
  simp only [imageField,slotFrequency,norm_mul,norm_prod,f,Finset.prod_mul_distrib,d]
  rw [mul_right_comm _ ‖((↑(2*π*h):ℂ)⁻¹)^(S.degree+1)‖]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg d)
  rw [mul_assoc]
  have h' : ∏ j, ‖G j (z.1 (previous j)) (z.1 j) (z.2 j)‖ ≤
      (∏ j, M j) * ∏ j, (1+|z.2 j/h|) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hM j _ _ _)
  gcongr

end Polygon.Transfer.NormalForm.Sectors.Mesh

