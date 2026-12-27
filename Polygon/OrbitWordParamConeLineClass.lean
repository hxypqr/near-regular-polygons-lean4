import Polygon.OrbitWordParamConeEulerBand

/-! # Smooth amplitudes on one translation chart -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Cone
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet
open scoped ContDiff

variable {r s h p T w ψ a b : ℝ}


namespace Slab.Slice
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}


abbrev Fam (Z : Type) := ℝ → Z → ℝ → ℂ

def along (F : Fam Z) : Fam Z := fun h z => deriv (F h z)

def flat (F : Fam Z) (S : Set Z) :=
  ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ S, ∀ t ∈ ({0,1} : Set ℝ),
    F h z =ᶠ[𝓝 t] fun _ => 0

def Regular (S : Set Z) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Z → ℝ → E) :=
  ∀ w ∈ S ×ˢ Icc (0:ℝ) 1, ContDiffAt ℝ ∞ (Function.uncurry f) w

lemma Regular.at_time {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → ℝ → E} (hf : Regular S f) {z : Z} (hz : z ∈ S) {t : ℝ} (ht : t ∈ Icc 0 1) :
    ContDiffAt ℝ ∞ (f z) t :=
  (hf (z,t) ⟨hz,ht⟩).comp t (f:=fun u => (z,u)) (by fun_prop)

lemma Regular.slope {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Z → ℝ → E} (hf : Regular S f) : Regular S (fun z => deriv (f z)) := by
  intro w hw
  have ha : ContDiffAt ℝ ∞ (Function.uncurry (fun p : Z × ℝ => f p.1)) (w,w.2) :=
    (hf w hw).comp (g:=Function.uncurry f) (f:=fun r : (Z × ℝ) × ℝ => (r.1.1,r.2)) (w,w.2)
      (by fun_prop)
  have hb : ContDiffAt ℝ ∞ (@Prod.snd Z ℝ) w := contDiff_snd.contDiffAt
  exact (ha.fderiv hb (m:=∞) (by simp)).clm_apply (contDiffAt_const (c:=(1:ℝ)))

lemma Regular.cast {f : Z → ℝ → ℝ} (hf : Regular S f) :
    Regular S (fun z t => (f z t : ℂ)) :=
  fun w hw => Complex.ofRealCLM.contDiff.contDiffAt.comp w (hf w hw)

def Mode (W : Slab) (D : Z → ℝ → ℝ) (p : Z → ℝ) (j : ℕ) : Fam Z :=
  fun h z t => iteratedDeriv j (fun d => W.semiAmplitude h d (p z)) (D z t)

inductive Piece (S : Set Z) : Fam Z → Prop where
  | fixed {f : Z → ℝ → ℂ} (hf : Regular S f) : Piece S (fun _ => f)
  | mode (W : Slab) {D : Z → ℝ → ℝ} {p : Z → ℝ} (j : ℕ) (hD : Regular S D)
      (hd : ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, 0 < D z t)
      (hp : ContinuousOn p S) (hne : ∀ z ∈ S, p z ≠ 0) : Piece S (Mode W D p j)
  | add {F G : Fam Z} (f : Piece S F) (g : Piece S G) : Piece S (F+G)
  | mul {F G : Fam Z} (f : Piece S F) (g : Piece S G) : Piece S (F*G)
  | localize {F G : Fam Z} (f : Piece S F)
      (he : ∀ h ∈ Ioc (0:ℝ) 1, ∀ z ∈ S, ∀ t ∈ Icc (0:ℝ) 1, G h z =ᶠ[𝓝 t] F h z) :
      Piece S G

lemma mode_inner (W : Slab) {D : ℝ} (hd : 0 < D) (h p : ℝ) (j : ℕ) :
    ContDiffAt ℝ ∞ (iteratedDeriv j (fun d => W.semiAmplitude h d p)) D := by
  induction j with
  | zero =>
    rw [iteratedDeriv_zero]
    exact (W.semi_smooth h (z:=(D,p)) hd).comp D (f:=fun d => (d,p)) (by fun_prop)
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact (ih.fderiv_right (by simp : ∞ + 1 ≤ (∞ : WithTop ℕ∞))).clm_apply
      (contDiffAt_const (c:=(1:ℝ)))

variable {F G : Fam Z}

lemma Piece.smooth (H : Piece S F) {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) {z : Z} (hz : z ∈ S)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ContDiffAt ℝ ∞ (F h z) t := by
  induction H with
  | fixed hf => exact hf.at_time hz ht
  | mode W j hD hd hp hn =>
    exact (mode_inner W (hd z hz t ht) h _ j).comp t (hD.at_time hz ht)
  | add _ _ ih₁ ih₂ => exact ih₁.add ih₂
  | mul _ _ ih₁ ih₂ => exact ih₁.mul ih₂
  | localize _ he ih => exact ih.congr_of_eventuallyEq (he h hh z hz t ht)

end Slab.Slice


end Polygon.Transfer.NormalForm.Cone
