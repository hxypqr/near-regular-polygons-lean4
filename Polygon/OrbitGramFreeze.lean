import Polygon.OrbitGramAxis
import Polygon.OrbitGramWindow

/-! # Evaluation of the leading term at the reference shape -/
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

lemma phase_at_zero {φ : ℝ × W → ℝ} (v : W) :
    Drift.shift φ (0,v) = fderiv ℝ φ (0,v) (1,0) := by
  simp [Drift.shift,Drift.sample,Measure.real,Real.volume_Icc]

lemma main_error {a b : Variables k → ℂ} {M h : ℝ} (hh : 0 < h)
    (he : ‖(∫ r, a (axis k r)) - ∫ r, b (axis k r)‖ ≤ M*h) (m : ℕ) :
    ‖mainTerm m a h - mainTerm m b h‖ ≤ Longitudinal.base k * M * h^((m:ℝ)/2) := by
  have hb : 0 < Longitudinal.base k := by unfold Longitudinal.base; positivity
  rw [mainTerm,mainTerm,← smul_sub,← mul_sub,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ Longitudinal.base k * h^((m:ℝ)/2-1)),
    norm_mul,norm_phase,one_mul]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [Real.rpow_sub_one hh.ne']
  field_simp

theorem Patch.frozen (H : G.Patch b u p F D)
    {φ : ℝ × ℝ → E → ℝ} {O : Set (Variables k)} {δ : ℝ} (hδ : 0 < δ)
    (h : Along F φ (slab δ) O) {φ₀ : E → ℝ} (h₀ : ∀ s, φ (0,s) = φ₀)
    (he : ∀ v ∈ D.U, φ₀ (D.push v) = energy v)
    (hv : IsOpen O) (hK : IsCompact K) (hk : K ⊆ O) (hd : K ⊆ D.g '' D.U)
    (a : ℝ × ℝ → E → ℂ)
    (ha : ∀ w ∈ slab δ, ∀ v, ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × Variables k => a z.1 (F z.2)) (w,v))
    (hs : ∀ w ∈ slab δ, tsupport (a w ∘ F) ⊆ K) :
    ∃ C : ℝ, ∀ r ∈ Ioc (0:ℝ) (δ/2), ∀ s ∈ Icc (0:ℝ) 1, ∀ d m : ℕ, d + m = k+1 →
      ‖physicalMass k d (φ (r,s)) (a (r,s)) r -
        mainTerm m (G.readout b F D.U (movingAmplitude F φ a (0,s))) r‖ ≤
        C * r ^ ((m:ℝ)/2) := by
  have ho : IsOpen (slab δ) := isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨ha',hs'⟩ := h.adjust ho hv hK hk a ha hs
  have ht := H.axis_smooth ho hK hd _ ha' hs'
  obtain ⟨M,hM⟩ := difference_bound ho ht (slab_small hδ)
  obtain ⟨C,hC⟩ := H.moving h h₀ he (isCompact_Icc.prod isCompact_Icc) ho
    (slab_small hδ) hv hK hk hd a ha hs
  refine ⟨C + Longitudinal.base k * M,fun r hr s h' d m hdm => ?_⟩
  have hl := hM r hr s h'
  simp only [H.readout_eq] at hl
  have h₁ := hC (r,s) ⟨⟨hr.1.le,hr.2⟩,h'⟩ hr.1 d m hdm
  rw [add_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add h₁ (main_error hr.1 hl m))

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

