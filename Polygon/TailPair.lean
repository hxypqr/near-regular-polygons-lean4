import Polygon.TailNeumann

/-! Analytic dependence and quadratic bounds for a bilinear trace pairing. -/
noncomputable section
namespace Polygon.Tail
open Metric
variable {A B W Y : Type} [NormedAddCommGroup A] [NormedSpace ℂ A]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [NormedAddCommGroup W] [NormedSpace ℂ W]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y]

lemma pair_analytic {x : W} {G : W → A} {L : W → A →L[ℂ] B}
    (T : B →L[ℂ] B →L[ℂ] Y) (hg : AnalyticAt ℂ G x) (hl : AnalyticAt ℂ L x) :
    AnalyticAt ℂ (fun w => T (L w (G w)) (L w (G w))) x := by
  have h : AnalyticAt ℂ (fun w => L w (G w)) x :=
    ((ContinuousLinearMap.apply ℂ B (E:=A)).analyticAt_bilinear _).comp (hg.prod hl)
  exact (T.analyticAt_bilinear _).comp (h.prod h)

lemma pair_bound (T : B →L[ℂ] B →L[ℂ] Y) (L : A →L[ℂ] B) (g : A)
    {C b H : ℝ} (ht : ‖T‖ ≤ C) (hl : ‖L‖ ≤ C) (hg : ‖g‖ ≤ 2*(b*(1+H))) :
    ‖T (L g) (L g)‖ ≤ (C*(C*(2*b))^2)*(1+H)^2 := by
  have hc := (norm_nonneg T).trans ht
  have hh := (L.le_opNorm g).trans (mul_le_mul hl hg (norm_nonneg _) hc)
  have hk := (T.le_opNorm (L g)).trans (mul_le_mul ht hh (norm_nonneg _) hc)
  refine ((T (L g)).le_opNorm _).trans ((mul_le_mul hk hh (norm_nonneg _)
    ((norm_nonneg _).trans hk)).trans ?_)
  exact le_of_eq (by ring)

end Polygon.Tail
