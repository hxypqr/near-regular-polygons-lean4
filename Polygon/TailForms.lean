import Polygon.TailGerm
import Polygon.TailSpectrum
import Polygon.TailPencil

/-! # Analytic form coefficients and real eigenspaces

The operator algebra may vary with the threshold. The two coefficient
maps are independent of the threshold. Their values are the energy
and mass coefficients, before normalization by the reference spectrum.
The input on real domains is a similarity of operators, with no
assumption on their traces. -/
noncomputable section
namespace Polygon.Tail
open Filter Topology Metric OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {H : ℝ}
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {e : ℕ → E}

abbrev Coeff (V : Type) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] :=
  V × (E →L[ℂ] E)

structure Normalized (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W)
    (he : Orthonormal ℂ e) (f : W → Coeff V E) (H : ℝ) where
  A : Type
  [ringA : NormedRing A]
  [algA : NormedAlgebra ℂ A]
  [compA : CompleteSpace A]
  [ntA : Nontrivial A]
  u : Aˣ
  diag : ∀ M : ℝ, (∀ j z, |Complex.re z-H| = |Complex.im z| →
    diagonal R j z ≤ M) → ‖(↑u⁻¹:A)‖ ≤ M
  perturb : Coeff V E →L[ℂ] A
  bound : ‖perturb‖ ≤ 2
  act : HS →L[ℂ] A →L[ℂ] Fibers
  contract : ‖act‖ ≤ 1
  spectral : ∀ᶠ x in 𝓝 0,
    Spectrum (body hn hR x) H
      (act (massCLM R he (f (J x)).2)
        (Ring.inverse ((u:A) + perturb (f (J x)-f 0))))

attribute [instance] Normalized.ringA Normalized.algA Normalized.compA Normalized.ntA

variable {he : Orthonormal ℂ e} {f : W → Coeff V E}

def Normalized.pencil (P : Normalized hn hR J he f H) (hH : Level R H)
    {C r M : ℝ} (ha : AnalyticOnNhd ℂ f (ball 0 r))
    (hd : ∀ z ∈ ball 0 r, ‖f z - f 0‖ ≤ C*‖z‖)
    (hb : ∀ z ∈ ball 0 r, ‖f z‖ ≤ C)
    (hM : 1 ≤ M) (hD : 2*C ≤ M) (hL : ‖massCLM R he‖*C ≤ M) :
    Pencil hn hR J H M r where
  A := P.A
  B := Fibers
  u := P.u
  diag := P.diag
  d z := P.perturb (f z - f 0)
  L z := P.act (massCLM R he (f z).2)
  T := pairedTrace
  da z hz := (P.perturb.analyticAt _).comp ((ha z hz).sub (analyticAt_const (v:=f 0)))
  la z hz := (P.act.analyticAt _).comp ((massCLM R he).analyticAt _ |>.comp
    (((ContinuousLinearMap.snd ℂ V (E →L[ℂ] E)).analyticAt _).comp (ha z hz)))
  db z hz := by
    refine (P.perturb.le_opNorm _).trans ((mul_le_mul P.bound (hd z hz)
      (norm_nonneg _) (by norm_num)).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hD (norm_nonneg _)
  lb z hz := by
    have hm : ‖(f z).2‖ ≤ C := (le_max_right _ _).trans (by
      rw [← Prod.norm_def]; exact hb z hz)
    refine (P.act.le_opNorm _).trans ((mul_le_mul_of_nonneg_right P.contract
      (norm_nonneg _)).trans ?_)
    rw [one_mul]
    exact ((massCLM R he).le_opNorm _).trans
      ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans hL)
  tb := pairedTrace_bound.trans hM
  real_trace := by
    filter_upwards [P.spectral,avoid hn hR hH] with x hx hx'
    exact hx.trace hx'

def Forms (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W) : Prop :=
  ∃ (E V : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
    (_ : CompleteSpace E) (_ : NormedAddCommGroup V) (_ : NormedSpace ℂ V)
    (_ : CompleteSpace V) (e : ℕ → E) (he : Orthonormal ℂ e)
    (f : W → Coeff V E), AnalyticAt ℂ f 0 ∧
    ∀ H, Level R H → Nonempty (Normalized hn hR J he f H)

theorem Forms.pencils (h : Forms hn hR J) : Pencils hn hR J := by
  obtain ⟨E,V,aE,iE,cE,aV,nV,cV,e,he,f,hf,hP⟩ := h
  obtain ⟨C,r,_,hr,ha,hd,hb⟩ := germ_bounds f hf
  let M := max 1 (max (2*C) (‖massCLM R he‖ * C))
  have hM : 1 ≤ M := le_max_left _ _
  refine ⟨M,r,zero_lt_one.trans_le hM,hr,fun H hH => ?_⟩
  obtain ⟨P⟩ := hP H hH
  exact ⟨P.pencil hH ha hd hb hM (le_max_of_le_right (le_max_left _ _))
    (le_max_of_le_right (le_max_right _ _))⟩

theorem Forms.estimates (h : Forms hn hR J) : Estimates hn hR := h.pencils.estimates

end Polygon.Tail
