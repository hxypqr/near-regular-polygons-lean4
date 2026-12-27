import Polygon.TailScaledDiagonal

/-! Normalization of actual coefficient pairs. Only boundedness on the
two lines and the algebraic pullback identities are used. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Metric OrbitMark OrbitFactor
open scoped InnerProductSpace

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {H : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {e : ℕ → E} {b : HilbertBasis ℕ ℂ F} {ι : F →L[ℂ] E}
    {f : W → Coeff (Operators F) E}

structure Lines (R : Body) (b : HilbertBasis ℕ ℂ F) (ι : F →L[ℂ] E) (H : ℝ) where
  A : Type
  [ringA : NormedRing A]
  [algA : NormedAlgebra ℂ A]
  [compA : CompleteSpace A]
  [ntA : Nontrivial A]
  φ : Bool → ℝ → A →ₐ[ℂ] Operators F
  sup : ∀ a : A, ∀ M : ℝ, (∀ q s, ‖φ q s a‖ ≤ M) → ‖a‖ ≤ M
  ev : ∀ q s Y, ‖φ q s Y‖ ≤ ‖Y‖
  cont : ∀ q Y, Continuous (fun s => φ q s Y)
  S : Bool → ℝ → F ≃L[ℂ] F
  scale : ∀ q s i, S q s (b i) =
    (multiplier R (point H (velocity q) s) i:ℂ) • b i
  scales : ∀ q, Continuous (fun s => (S q s).toContinuousLinearMap)
  δ : Coeff (Operators F) E →ₗ[ℂ] A
  unit : IsUnit (δ (1,1))
  eqn : ∀ X q s, φ q s (δ X) = scaledOp (S q s) X.1 -
    point H (velocity q) s • scaledOp (S q s) (gram ι X.2)

attribute [instance] Lines.ringA Lines.algA Lines.compA Lines.ntA

namespace Lines
variable (P : Lines R b ι H)

def scaling : Scale F P.A where
  φ := P.φ
  S := P.S
  contract q s := multiplier_bound (P.scale q s)
  point_bound := P.ev
  point_cont := P.cont
  cont := P.scales

lemma norm_bound (he : Orthonormal ℂ e) (hι : ∀ i, ι (b i) = (invRoot R i:ℂ) • e i)
    (X : Coeff (Operators F) E) : ‖P.δ X‖ ≤ 2 * ‖X‖ := by
  apply P.sup
  intro q s
  rw [P.eqn]
  exact scaled_perturb ι _ _ (multiplier_adjoint (P.scale q s)) (multiplier_bound (P.scale q s))
    (normalized_mass_bound he hι (P.scale q s)) X

def representation (he : Orthonormal ℂ e) (hι : ∀ i, ι (b i) = (invRoot R i:ℂ) • e i)
    (hf : f 0 = (1,1)) : Representation R he b (gramCLM ι) f H where
  A := P.A
  u := P.unit.unit
  φ := P.φ
  sup := P.sup
  S := P.S
  reference q s i := by
    rw [P.unit.unit_spec,P.eqn]
    exact unperturbed_mode he hι (P.scale q s) i
  perturb := P.δ.mkContinuous 2 (P.norm_bound he hι)
  bound := ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (P.norm_bound he hι)
  action := P.scaling.ops.act b
  contract := P.scaling.ops.bound b
  entries B Y q s i j := by
    rw [LineOps.entries,col_mass b R he B (gramCLM ι B) (gram_matrix R ι b e hι B)]
    rfl
  pencil := by
    filter_upwards with z q s y
    change P.φ q s ((↑P.unit.unit:P.A) + P.δ (f z - f 0)) y = _
    rw [P.unit.unit_spec,map_sub,hf,add_sub_cancel,P.eqn,sub_apply,
        smul_apply,scaled_apply,scaled_apply,map_sub,map_smul]
    rfl

end Lines

def Coefficients (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W) : Prop :=
  ∃ (E F : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F)
    (_ : CompleteSpace F) (e : ℕ → E) (b : HilbertBasis ℕ ℂ F) (ι : F →L[ℂ] E)
    (f : W → Coeff (Operators F) E), Orthonormal ℂ e ∧
    (∀ i, ι (b i) = (invRoot R i:ℂ) • e i) ∧ f 0 = (1,1) ∧ AnalyticAt ℂ f 0 ∧
    WeakModes hn hR J b (gramCLM ι) f ∧ ∀ H, Level R H → Nonempty (Lines R b ι H)

theorem Coefficients.pullback (h : Coefficients hn hR J) : Pullback hn hR J := by
  obtain ⟨E,F,aE,iE,cE,aF,iF,cF,e,b,ι,f,he,hι,h₀,hf,hw,hP⟩ := h
  refine ⟨E,F,aE,iE,cE,aF,iF,cF,e,he,b,gramCLM ι,f,hf,hw,fun H hH => ?_⟩
  obtain ⟨P⟩ := hP H hH
  exact ⟨P.representation he hι h₀⟩

theorem Coefficients.estimates (h : Coefficients hn hR J) : Estimates hn hR :=
  h.pullback.estimates

end Polygon.Tail
