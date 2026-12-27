import Polygon.OrbitGramLink

/-! # Exact weighted graph form of the developed action -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


def jump (b x : Samples k) (i : Fin (k+1)) := b i * x i - x (previous i)

def edgeForm (G : CornerPlan e T X) (b : Samples k) (v : Variables k)
    (x y : Samples k) (i : Fin (k+1)) :=
  if i ∈ G.cuts then
    wt (v.1.2 i) (beforeGap e X v.1.1 i) (v.2 (previous i)) * x (previous i) * y (previous i) +
    wt (v.1.2 i) (afterGap e X v.1.1 i) (v.2 i) * x i * y i
  else
    wt (v.1.2 i) (straightGap T v.1.1 i) (jump b v.2 i) * jump b x i * jump b y i

def graphForm (G : CornerPlan e T X) (b : Samples k) : Gram.Field (Variables k) (k+1) :=
  fun v x y => ∑ i, G.edgeForm b v x y i

theorem Spaced.exact_form (h : G.Spaced u) (b p z : Samples k) :
    G.graphForm b ((u,p),z) z z = 2*(G.developedAction b u p z - pair u p) := by
  unfold graphForm developedAction pair
  rw [← Finset.sum_sub_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [edgeForm,developedGap]
  split
  · rename_i hi
    rw [wt_exact _ ((h i).1 hi).1,wt_exact _ ((h i).1 hi).2]
    unfold beforeGap afterGap
    have hc : dist (X (previous i)) (tip (e i+1)) + dist (X i) (tip (e i+1)) = T i :=
      G.corner i hi
    rw [← hc]
    ring
  · rename_i hi
    rw [wt_exact _ ((h i).2 hi)]
    unfold straightGap jump
    ring

lemma Spaced.smooth (h : G.Spaced u) (b p : Samples k) (z : Samples k)
    {x y : Variables k → Samples k} (hx : ContDiffAt ℝ ω x ((u,p),z))
    (hy : ContDiffAt ℝ ω y ((u,p),z)) :
    ContDiffAt ℝ ω (fun v => G.graphForm b v (x v) (y v)) ((u,p),z) := by
  unfold graphForm
  apply ContDiffAt.sum
  intro i _
  simp only [edgeForm]
  by_cases hi : i ∈ G.cuts
  · simp only [hi,if_true]
    apply ContDiffAt.add
    · refine ((wt_smooth (d:=((u,p),z)) (r:=fun v => v.1.2 i) ?_ ?_ ?_ ((h i).1 hi).1).mul
        (contDiffAt_pi.mp hx (previous i))).mul (contDiffAt_pi.mp hy (previous i))
      all_goals first | fun_prop | unfold beforeGap; fun_prop
    · refine ((wt_smooth (d:=((u,p),z)) (r:=fun v => v.1.2 i) ?_ ?_ ?_ ((h i).1 hi).2).mul
        (contDiffAt_pi.mp hx i)).mul (contDiffAt_pi.mp hy i)
      all_goals first | fun_prop | unfold afterGap; fun_prop
  · simp only [hi,if_false]
    unfold jump straightGap
    refine ((wt_smooth (d:=((u,p),z)) (r:=fun v => v.1.2 i) ?_ ?_ ?_ ((h i).2 hi)).mul ?_).mul ?_ <;> fun_prop

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

