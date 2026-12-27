import Polygon.TailForms
import Polygon.TailReference

/-! Weak generalized eigenbases are independent of ray, gap and heat time. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology OrbitMark OrbitFactor
open scoped InnerProductSpace

lemma velocity_on (q : Bool) : OnRay (velocity q) := by
  cases q
  · exact hi_on
  · exact lo_on

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {H : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {e : ℕ → E} {he : Orthonormal ℂ e}
    {b : HilbertBasis ℕ ℂ F}

abbrev Operators (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℂ F] := F →L[ℂ] F

variable {m : Operators E →L[ℂ] Operators F} {f : W → Coeff (Operators F) E}

def WeakModes (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W)
    (b : HilbertBasis ℕ ℂ F) (m : Operators E →L[ℂ] Operators F)
    (f : W → Coeff (Operators F) E) : Prop :=
  ∀ᶠ x in 𝓝 0, ∃ U : F ≃L[ℂ] F, ∀ j,
    (f (J x)).1 (U (b j)) = (eigen (body hn hR x) j:ℂ) • m (f (J x)).2 (U (b j))

structure Representation (R : Body) (he : Orthonormal ℂ e) (b : HilbertBasis ℕ ℂ F)
    (m : Operators E →L[ℂ] Operators F) (f : W → Coeff (Operators F) E) (H : ℝ) where
  A : Type
  [ringA : NormedRing A]
  [algA : NormedAlgebra ℂ A]
  [compA : CompleteSpace A]
  [ntA : Nontrivial A]
  u : Aˣ
  φ : Bool → ℝ → A →ₐ[ℂ] Operators F
  sup : ∀ a : A, ∀ M : ℝ, (∀ q s, ‖φ q s a‖ ≤ M) → ‖a‖ ≤ M
  S : Bool → ℝ → F ≃L[ℂ] F
  reference : ∀ q s i, φ q s u (b i) = mode R i (point H (velocity q) s) • b i
  perturb : Coeff (Operators F) E →L[ℂ] A
  bound : ‖perturb‖ ≤ 2
  action : HS →L[ℂ] A →L[ℂ] Fibers
  contract : ‖action‖ ≤ 1
  entries : ∀ B Y q s i j,
    matrix q s (action (massCLM R he B) Y) (i,j) =
      ⟪b i,recover (S q s) (φ q s Y) (m B) (b j)⟫_ℂ
  pencil : ∀ᶠ z in 𝓝 0, ∀ q s y,
    φ q s ((u:A) + perturb (f z-f 0)) y =
      S q s ((f z).1 (S q s y) - point H (velocity q) s • m (f z).2 (S q s y))

attribute [instance] Representation.ringA Representation.algA Representation.compA Representation.ntA

def Representation.normalized (P : Representation R he b m f H)
    (hf : AnalyticAt ℂ f 0) (hw : WeakModes hn hR J b m f) (hH : Level R H) :
    Normalized hn hR J he f H where
  A := P.A
  u := P.u
  diag M hm := P.sup _ _ fun q s =>
    base_bound R P.u (P.φ q s) b (P.reference q s)
      (fun i => hm i _ (point_ray H s (velocity_on q)))
  perturb := P.perturb
  bound := P.bound
  act := P.action
  contract := P.contract
  spectral := by
    have hj : Tendsto J (𝓝 0) (𝓝 0) := by
      simpa only [map_zero] using J.continuous.tendsto 0
    have ht : Tendsto (fun x => P.perturb (f (J x)-f 0)) (𝓝 0) (𝓝 0) := by
      have h := (P.perturb.continuous.tendsto _).comp
        ((hf.continuousAt.tendsto.comp hj).sub_const (f 0))
      rw [sub_self,map_zero] at h
      exact h
    have hp := inv_pos.mpr (norm_pos_iff.mpr (P.u⁻¹).ne_zero)
    filter_upwards [hw,avoid hn hR hH,hj.eventually P.pencil,
      ht.norm.eventually (gt_mem_nhds (by rw [norm_zero]; exact hp : ‖(0:P.A)‖ < ‖(↑P.u⁻¹:P.A)‖⁻¹))]
      with x hx hne hx' hsmall q s
    obtain ⟨U,hU⟩ := hx
    let a := (P.u:P.A) + P.perturb (f (J x)-f 0)
    have ha : IsUnit a := (P.u.add _ hsmall).isUnit
    exact ⟨{ E := F
             b := b
             U := U
             D := recover (P.S q s) (P.φ q s (Ring.inverse a)) (m (f (J x)).2)
             entries := P.entries _ _ q s
             spectral := fun j => recover_mode (P.φ q s) (P.S q s)
               (f (J x)).1 (m (f (J x)).2) ha (velocity_on q) (hne j) (hx' q s) (hU j) }⟩

def Pullback (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W) : Prop :=
  ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : CompleteSpace F) (e : ℕ → E) (he : Orthonormal ℂ e)
    (b : HilbertBasis ℕ ℂ F) (m : Operators E →L[ℂ] Operators F)
    (f : W → Coeff (Operators F) E), AnalyticAt ℂ f 0 ∧ WeakModes hn hR J b m f ∧
    ∀ H, Level R H → Nonempty (Representation R he b m f H)

theorem Pullback.forms (h : Pullback hn hR J) : Forms hn hR J := by
  obtain ⟨E,F,aE,iE,cE,aF,iF,cF,e,he,b,m,f,hf,hw,hP⟩ := h
  refine ⟨E,Operators F,aE,iE,cE,inferInstance,inferInstance,inferInstance,e,he,f,hf,fun H hH => ?_⟩
  obtain ⟨P⟩ := hP H hH
  exact ⟨P.normalized hf hw hH⟩

theorem Pullback.estimates (h : Pullback hn hR J) : Estimates hn hR := h.forms.estimates

end Polygon.Tail
