import Polygon.TailResolvent
import Polygon.TailDiagonal
import Polygon.TailPair

/-! # Reduction to normalized pencils on the two lines

For each spectral level, A models the bounded operator profiles and B
the Hilbert-Schmidt profiles. The regular pencil is diagonal. Its
normalized perturbation and the mass factors are analytic on a fixed
ball. The real spectral identification is required only as a germ.
No complex inverse, heat trace estimate, or contour formula is an input.
-/
noncomputable section
namespace Polygon.Tail
open Filter Topology Set Metric OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}
    {H C r : ℝ}

lemma level_separated (hH : Level R H) (j : ℕ) : gapRadius R ≤ |H - eigen R j| := by
  rcases hH with rfl|⟨i,rfl⟩
  · exact gap_zero R j
  · exact gapHeight_dist R i j

structure Pencil (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W) (H C r : ℝ) where
  A : Type
  [ringA : NormedRing A]
  [algA : NormedAlgebra ℂ A]
  [compA : CompleteSpace A]
  [ntA : Nontrivial A]
  B : Type
  [addB : NormedAddCommGroup B]
  [spaceB : NormedSpace ℂ B]
  u : Aˣ
  diag : ∀ M : ℝ, (∀ j z, |Complex.re z-H| = |Complex.im z| →
    diagonal R j z ≤ M) → ‖(↑u⁻¹:A)‖ ≤ M
  d : W → A
  L : W → A →L[ℂ] B
  T : B →L[ℂ] B →L[ℂ] Rays
  da : AnalyticOnNhd ℂ d (ball 0 r)
  la : AnalyticOnNhd ℂ L (ball 0 r)
  db : ∀ z ∈ ball 0 r, ‖d z‖ ≤ C*‖z‖
  lb : ∀ z ∈ ball 0 r, ‖L z‖ ≤ C
  tb : ‖T‖ ≤ C
  real_trace : ∀ᶠ x in 𝓝 0,
    let G := L (J x) (Ring.inverse ((u:A)+d (J x)))
    T G G = resolvent (body hn hR x) H

attribute [instance] Pencil.ringA Pencil.algA Pencil.compA Pencil.ntA Pencil.addB Pencil.spaceB

def Pencils (hn : 3 ≤ n) (hR : Regular n R) (J : space n →L[ℝ] W) : Prop :=
  ∃ C r : ℝ, 0 < C ∧ 0 < r ∧ ∀ H, Level R H → Nonempty (Pencil hn hR J H C r)

theorem Pencils.resolvents (h : Pencils hn hR J) : Resolvents hn hR J where
  bounds := by
    obtain ⟨C,r,hC,hr,hP⟩ := h
    let b := factor R
    have hb : 0 < b := factor_pos R
    let c := min r ((1/2)/(b*C))
    have hc : 0 < c := by unfold c;positivity
    have hsmall : b*C*c ≤ 1/2 := by
      rw [mul_comm,← le_div_iff₀ (mul_pos hb hC)]
      exact min_le_right _ _
    refine ⟨c,C*(C*(2*b))^2,hc,fun H hH => ?_⟩
    obtain ⟨P⟩ := hP H hH
    have hs : ball (0:W) (window c H) ⊆ ball (0:W) r :=
      ball_subset_ball ((div_le_self hc.le (le_add_of_nonneg_right hH.nonneg)).trans
        (min_le_left _ _))
    have hu : ‖(↑P.u⁻¹:P.A)‖ ≤ b*(1+H) :=
      P.diag _ fun j _ hz => diagonal_bound hH.nonneg j (level_separated hH j) hz
    obtain ⟨ha,hnorm⟩ := ball_inverse hH.nonneg hb hC hsmall P.u hu P.d (P.da.mono hs)
      (fun z hz => P.db z (hs hz))
    let G := fun z => P.L z (Ring.inverse ((P.u:P.A)+P.d z))
    exact ⟨fun z => P.T (G z) (G z),fun z hz =>
      pair_analytic P.T (ha z hz) (P.la z (hs hz)),fun z hz =>
      pair_bound P.T _ _ P.tb (P.lb z (hs hz)) (hnorm z hz),P.real_trace⟩

theorem Pencils.estimates (h : Pencils hn hR J) : Estimates hn hR :=
  h.resolvents.estimates

end Polygon.Tail
