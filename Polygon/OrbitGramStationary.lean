import Polygon.OrbitGramTransport
import Polygon.OrbitGramPhysical

/-! # Uniform stationary phase on a real reflected sheet, with no jet hypothesis -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


open MeasureTheory Hexagon.Packet
variable {E : Type} [MeasureSpace E] {F : Variables k ≃ᵐ E} {D : Longitudinal.Chart k E}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U P : Set W} {K : Set (Variables k)}

def readout (G : CornerPlan e T X) (b : Samples k) (F : Variables k ≃ᵐ E)
    (U : Set (Variables k)) (a : E → ℂ) (v : Variables k) :=
  U.indicator (fun y => (√(Gram.matrix (G.graphForm b) y).det)⁻¹ • a (F y)) v

lemma Patch.readout_eq (H : G.Patch b u p F D) (a : E → ℂ) (r : ℝ × ℝ) :
    D.density a (axis k r) = G.readout b F D.U a (axis k r) := by
  by_cases h : axis k r ∈ D.U
  · obtain ⟨he,_,hj⟩ := H.on_axis _ h
    unfold Longitudinal.Chart.density readout
    rw [indicator_of_mem h,indicator_of_mem h,Longitudinal.Chart.push,H.frame_eq]
    unfold axis
    rw [he,hj]
  simp [Longitudinal.Chart.density,readout,h]

def physicalMass (k d : ℕ) (φ : E → ℝ) (a : E → ℂ) (h : ℝ) :=
  (√h:ℂ)⁻¹^d * (((↑(2*π*h):ℂ)^(k+1))⁻¹ * ∫ x, phase (φ x / h) * a x)

lemma mass {φ : E → ℝ}
    (he : ∀ v ∈ D.U, φ (D.push v) = energy v)
    {a : E → ℂ} (hc : D.Covers a) (d : ℕ) (h : ℝ) :
    physicalMass k d φ a h = Longitudinal.measured d (D.density a) h := by
  let f := fun x => phase (φ x / h) * a x
  have hf : D.Covers f := fun v hv => hc v (right_ne_zero_of_mul hv)
  have hx : D.reduced f h = D.density a := by
    funext v
    by_cases hv : v ∈ D.U
    · simp only [Longitudinal.Chart.reduced,Longitudinal.Chart.density,indicator_of_mem hv,f,he v hv,
        Complex.real_smul]
      have hn : phase (energy v / h) ≠ 0 := Complex.exp_ne_zero _
      field_simp
    simp [Longitudinal.Chart.reduced,Longitudinal.Chart.density,hv]
  unfold physicalMass
  rw [D.change f hf h,hx]
  rfl

theorem Patch.stationary [FiniteDimensional ℝ W] (H : G.Patch b u p F D)
    {φ : E → ℝ} (he : ∀ v ∈ D.U, φ (D.push v) = energy v)
    (hP : IsCompact P) (ho : IsOpen U) (hU : P ⊆ U) (hK : IsCompact K)
    (hk : K ⊆ D.g '' D.U) (a : W → E → ℂ)
    (ha : ∀ w ∈ U, ∀ v, ContDiffAt ℝ ∞ (fun z : W × Variables k => a z.1 (F z.2)) (w,v))
    (hs : ∀ w ∈ U, tsupport (a w ∘ F) ⊆ K) :
    ∃ C : ℝ, ∀ w ∈ P, ∀ d m : ℕ, d + m = k+1 → ∀ h : ℝ, 0 < h →
      ‖physicalMass k d φ (a w) h - mainTerm m (G.readout b F D.U (a w)) h‖ ≤
        C * h ^ ((m:ℝ)/2) := by
  obtain ⟨R,M,ht⟩ := H.estimates hP ho hU hK hk a ha hs
  refine ⟨Longitudinal.base k * jetConstant k R M,fun w hw d m hdm h hh => ?_⟩
  obtain ⟨hc,hi,hj⟩ := ht _ hw
  rw [mass he hc]
  have hm : mainTerm m (D.density (a w)) h = mainTerm m (G.readout b F D.U (a w)) h := by
    simp only [mainTerm,H.readout_eq]
  rw [← hm]
  exact scaled_jet hdm hi hj hh

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

