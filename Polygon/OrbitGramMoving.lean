import Polygon.OrbitGramStationary
import Polygon.OrbitGramShift

/-! # Moving the first variation of the phase into the amplitude -/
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

variable {A : Set (ℝ × ℝ)} {O : Set (Variables k)} {φ : ℝ × ℝ → E → ℝ}

def liftPhase (F : Variables k ≃ᵐ E) (φ : ℝ × ℝ → E → ℝ) (z : ℝ × ℝ × Variables k) :=
  φ (z.1,z.2.1) (F z.2.2)

def movingAmplitude (F : Variables k ≃ᵐ E) (φ : ℝ × ℝ → E → ℝ)
    (a : ℝ × ℝ → E → ℂ) (w : ℝ × ℝ) (x : E) :=
  phase (Drift.shift (liftPhase F φ) (w.1,w.2,F.symm x)) * a w x

def Along (F : Variables k ≃ᵐ E) (φ : ℝ × ℝ → E → ℝ)
    (A : Set (ℝ × ℝ)) (O : Set (Variables k)) : Prop :=
  ∀ w ∈ A, ∀ v ∈ O, ∀ t ∈ Icc (0:ℝ) 1,
    ContDiffAt ℝ ∞ (liftPhase F φ) (t * w.1,w.2,v)

lemma Along.adjust (h : Along F φ A O) (ho : IsOpen A) (hv : IsOpen O)
    (hK : IsCompact K) (hk : K ⊆ O) (a : ℝ × ℝ → E → ℂ)
    (ha : ∀ w ∈ A, ∀ v, ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × Variables k => a z.1 (F z.2)) (w,v))
    (hs : ∀ w ∈ A, tsupport (a w ∘ F) ⊆ K) :
    (∀ w ∈ A, ∀ v, ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × Variables k => movingAmplitude F φ a z.1 (F z.2)) (w,v)) ∧
    ∀ w ∈ A, tsupport (movingAmplitude F φ a w ∘ F) ⊆ K := by
  let B : Set (ℝ × ℝ × Variables k) :=
    {z | (z.1,z.2.1) ∈ A ∧ z.2.2 ∈ O}
  have hB : IsOpen B := (ho.preimage (continuous_fst.prodMk continuous_snd.fst)).inter
    (hv.preimage continuous_snd.snd)
  have hd : ContDiffOn ℝ ∞ (Drift.shift (liftPhase F φ)) B :=
    Drift.smooth hB (fun z hz => h (z.1,z.2.1) hz.1 z.2.2 hz.2)
  constructor
  · intro w hw v
    by_cases h' : v ∈ K
    · have hm := hd.contDiffAt (hB.mem_nhds (show (w.1,w.2,v) ∈ B from ⟨hw,hk h'⟩))
      have hg := hm.comp (w,v) (show ContDiffAt ℝ ∞
        (fun z : (ℝ × ℝ) × Variables k => (z.1.1,z.1.2,z.2)) (w,v) by fun_prop)
      simp only [movingAmplitude,MeasurableEquiv.symm_apply_apply]
      exact ((show ContDiff ℝ ∞ phase from (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contDiffAt.comp _
        hg).mul (ha _ hw v)
    refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hw),
      continuousAt_snd.eventually (hK.isClosed.isOpen_compl.mem_nhds h')] with z hz hz'
    exact mul_eq_zero_of_right _ (not_ne_iff.mp fun he => hz' (hs z.1 hz (subset_tsupport _ he)))
  · intro w hw
    refine closure_minimal (fun v hv => hs w hw (subset_tsupport _ ?_)) hK.isClosed
    exact right_ne_zero_of_mul hv

lemma Along.identity (h : Along F φ A O) {w : ℝ × ℝ} (hw : w ∈ A) (hh : 0 < w.1)
    (a : ℝ × ℝ → E → ℂ) (hs : tsupport (a w ∘ F) ⊆ O) (d : ℕ) :
    physicalMass k d (φ w) (a w) w.1 =
      physicalMass k d (φ (0,w.2)) (movingAmplitude F φ a w) w.1 := by
  unfold physicalMass
  congr 2
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : a w x = 0
  · simp [movingAmplitude,hx]
  have hv : F.symm x ∈ O := hs (subset_tsupport _ (by simpa using hx))
  have hu := Drift.difference (φ:=liftPhase F φ) (w.1,w.2,F.symm x) (h w hw _ hv)
  simp only [liftPhase,MeasurableEquiv.apply_symm_apply,Prod.mk.eta] at hu
  have he : φ w x / w.1 = φ (0,w.2) x / w.1 +
      Drift.shift (liftPhase F φ) (w.1,w.2,F.symm x) := by
    field_simp
    linarith
  rw [he,phase_add,movingAmplitude,mul_assoc]

theorem Patch.moving (H : G.Patch b u p F D) (h : Along F φ A O)
    {φ₀ : E → ℝ} (h₀ : ∀ s, φ (0,s) = φ₀)
    (he : ∀ v ∈ D.U, φ₀ (D.push v) = energy v)
    {Q : Set (ℝ × ℝ)} (hQ : IsCompact Q) (ho : IsOpen A) (hq : Q ⊆ A) (hv : IsOpen O)
    (hK : IsCompact K) (hk : K ⊆ O) (hd : K ⊆ D.g '' D.U)
    (a : ℝ × ℝ → E → ℂ)
    (ha : ∀ w ∈ A, ∀ v, ContDiffAt ℝ ∞
      (fun z : (ℝ × ℝ) × Variables k => a z.1 (F z.2)) (w,v))
    (hs : ∀ w ∈ A, tsupport (a w ∘ F) ⊆ K) :
    ∃ C : ℝ, ∀ w ∈ Q, 0 < w.1 → ∀ d m : ℕ, d + m = k+1 →
      ‖physicalMass k d (φ w) (a w) w.1 -
        mainTerm m (G.readout b F D.U (movingAmplitude F φ a w)) w.1‖ ≤
        C * w.1 ^ ((m:ℝ)/2) := by
  obtain ⟨ha',hs'⟩ := h.adjust ho hv hK hk a ha hs
  obtain ⟨C,hC⟩ := H.stationary he hQ ho hq hK hd _ ha' hs'
  refine ⟨C,fun w hw hh d m hdm => ?_⟩
  rw [h.identity (hq hw) hh a ((hs w (hq hw)).trans hk),h₀]
  exact hC w hw d m hdm _ hh

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

