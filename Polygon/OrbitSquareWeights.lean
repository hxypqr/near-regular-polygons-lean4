import Polygon.OrbitSquareCoordRows

/-! # Reading the invariant quotient on parabolic curves

Along these curves the first two generators have weight two and
the remaining five have weight four. Products of two weight-two
generators are kept explicitly until the final comparison. -/
noncomputable section
namespace Polygon.OrbitFactor.Quad.Weighted
open Filter Topology

def paths (x : Params) (t : ℝ) : Slice :=
  chart ![t^2*x 0,t^2*x 1,t^2*x 2,t*x 3,t*x 4]

def w (x : Params) := x 3 ^ 2 + x 4 ^ 2
def d (x : Params) := x 3 ^ 2 - x 4 ^ 2
def low (r : Square.Row) (x : Params) := r 0 * x 0 + r 1 * w x
def high (r : Square.Row) (x : Params) :=
  r 2 * x 1 ^ 2 + r 3 * x 1 * d x + r 4 * d x ^ 2 +
  r 5 * x 2 ^ 2 + r 6 * x 2 * x 3 * x 4

def residual (a b c : ℝ) (x : Params) := a*x 0 ^ 2 + b*x 0*w x + c*w x ^ 2

def Expansion (f : Slice → ℝ) (r : Square.Row) : Prop :=
  ∃ a b c : ℝ, ∀ x : Params, ∃ R : ℝ → ℝ, Continuous R ∧ ∀ t : ℝ,
    f (paths x t) = f 0 + t^2*low r x + t^4*(high r x + residual a b c x) + t^6*R t

lemma generator (i : Fin 7) : Expansion (generators i) (Pi.single i 1) := by
  refine ⟨0,0,0, fun x => ⟨fun _ => 0,continuous_const, fun t => ?_⟩⟩
  rw [paths, generators_chart, show generators i 0 = 0 by
    rw [← chart.map_zero, generators_chart]
    fin_cases i <;> simp]
  fin_cases i <;> simp +decide [low,high,residual,d,w] <;> ring

lemma constant (z : ℝ) : Expansion (fun _ => z) 0 := by
  refine ⟨0,0,0,fun x => ⟨fun _ => 0,continuous_const,fun t => ?_⟩⟩
  simp [low,high,residual]

variable {f g : Slice → ℝ} {r s : Square.Row}

lemma Expansion.add (hf : Expansion f r) (hg : Expansion g s) : Expansion (f+g) (r+s) := by
  obtain ⟨a,b,c,hf⟩ := hf
  obtain ⟨a',b',c',hg⟩ := hg
  refine ⟨a+a',b+b',c+c',fun x => ?_⟩
  obtain ⟨p,hp,ep⟩ := hf x
  obtain ⟨q,hq,eq⟩ := hg x
  refine ⟨p+q,hp.add hq, fun t => ?_⟩
  simp only [Pi.add_apply,ep,eq,low,high,residual]
  ring

lemma low_mix (a b : ℝ) (r s : Square.Row) (x : Params) :
    low (a • s + b • r) x = a * low s x + b * low r x := by
  simp only [low,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma high_mix (a b : ℝ) (r s : Square.Row) (x : Params) :
    high (a • s + b • r) x = a * high s x + b * high r x := by
  simp only [high,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma residual_mix (a b c a' b' c' u v : ℝ) (r s : Square.Row) (x : Params) :
    residual (u*a'+v*a+r 0*s 0) (u*b'+v*b+r 0*s 1+r 1*s 0)
      (u*c'+v*c+r 1*s 1) x =
      u*residual a' b' c' x + v*residual a b c x + low r x * low s x := by
  unfold residual low
  ring

end Polygon.OrbitFactor.Quad.Weighted
