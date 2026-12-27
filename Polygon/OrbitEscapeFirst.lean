import Polygon.OrbitGramRay
import Polygon.OrbitSeamRapid

/-! # Full first derivative of the unfolded physical phase -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}

namespace CornerPlan

private lemma first_pair {x y u v : Plane} {a b : ℝ} {f : Plane → Plane → ℝ}
    (hf : DifferentiableAt ℝ (Function.uncurry f) (x,y))
    (ha : HasDerivAt (fun t : ℝ => f (x + t • u) y) a 0)
    (hb : HasDerivAt (fun t : ℝ => f x (y + t • v)) b 0) :
    HasDerivAt (fun t : ℝ => f (x + t • u) (y + t • v)) (a+b) 0 := by
  have hx : HasDerivAt (fun t : ℝ => x + t • u) u 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const u).const_add x
  have hy : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add y
  have he := ha.unique (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hx.prodMk (hasDerivAt_const 0 y)) (by simp))
  have he' := hb.unique (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_const 0 x).prodMk hy) (by simp))
  rw [he,he',← map_add,Prod.mk_add_mk,add_zero,zero_add]
  exact hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hx.prodMk hy) (by simp)

lemma Located.leg_first (H : G.Located R) (hn : 3 ≤ n) (i : Fin (k+1)) (u v : Plane) :
    HasDerivAt (fun t : ℝ => Beam.pathLength (beams e T X) G.cutsᶜ 0 G.image i
      (X (previous i) + t • u) (X i + t • v))
      (-inner ℝ (G.leaving (previous i)) u + inner ℝ (G.entering i) v) 0 := by
  have hf := (H.analytic_gap hn i).differentiableAt (by simp)
  refine first_pair (f:=Beam.pathLength (beams e T X) G.cutsᶜ 0 G.image i)
    (hf.comp (f:=fun w : Plane × Plane => ((0:space n),w)) (X (previous i),X i) (by fun_prop)) ?_ ?_
  · have h := dist_first (H.ne_after (previous i)) u
    have he : unitDir (X (previous i)-G.after (previous i)) = -G.leaving (previous i) := by
      rw [unitDir,← neg_sub (G.after (previous i)),norm_neg,smul_neg]
      rfl
    rw [he,inner_neg_left] at h
    have hp : previous i + 1 = i := by rw [previous_sub,sub_add_cancel]
    simp only [after,hp] at h
    by_cases hi : i ∈ G.cuts
    · rw [if_pos hi] at h
      simp only [Beam.pathLength,Finset.mem_compl,hi,not_true_eq_false,if_false,cornerTime,beams]
      exact h.add_const _
    rw [if_neg hi] at h
    simp only [Beam.pathLength,Finset.mem_compl,hi,not_false_eq_true,if_true,trail,beams]
    simp only [dist_comm (Path.iso 0 _ _)]
    exact h
  unfold entering
  have h := dist_first (H.ne_before i) v
  by_cases hi : i ∈ G.cuts
  · simp only [before,if_pos hi] at h
    simp only [before,Beam.pathLength,Finset.mem_compl,hi,not_true_eq_false,if_false,if_true,cornerTime,beams]
    exact h.const_add _
  simp only [before,if_neg hi,dist_eq_norm,reverse_length] at h
  simp only [before,Beam.pathLength,Finset.mem_compl,hi,not_false_eq_true,if_true,if_false,trail,dist_eq_norm]
  exact h

def fullPhase (G : CornerPlan e T X) (z : space n) (v : CycleSpace k) :=
  Beam.action (beams e T X) G.cutsᶜ z T G.image (v.1 ∘ previous) v.1 v.2

lemma Located.full_analytic (H : G.Located R) (hn : 3 ≤ n) (p : Fin (k+1) → ℝ) :
    ContDiffAt ℝ ω (Function.uncurry G.fullPhase) (0,(X,p)) := by
  unfold Function.uncurry fullPhase Beam.action
  refine ContDiffAt.sum fun i _ => ?_
  refine (show ContDiffAt ℝ ω (fun w : space n × CycleSpace k => w.2.2 i) (0,(X,p)) from
    by fun_prop).mul (ContDiffAt.sub ?_ contDiffAt_const)
  exact (H.analytic_gap hn i).comp (f:=fun w : space n × CycleSpace k =>
    (w.1,w.2.1 (previous i),w.2.1 i)) (0,(X,p)) (by fun_prop)

lemma Located.full_first (H : G.Located R) (hn : 3 ≤ n) (d : Fin (k+1) → Plane) :
    fderiv ℝ (G.fullPhase 0) (X,1) (d,0) =
      ∑ i, inner ℝ (G.entering i - G.leaving i) (d i) := by
  have hf := (FastPatch.slice (f:=G.fullPhase)
    ((H.full_analytic hn 1).of_le (show ∞ ≤ ω by simp))).differentiableAt (by simp)
  have hx : HasDerivAt (fun t : ℝ => X + t • d) d 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const d).const_add X
  have hy := hf.hasFDerivAt.comp_hasDerivAt_of_eq 0
    (hx.prodMk (hasDerivAt_const (0:ℝ) (1 : Fin (k+1) → ℝ))) (by simp)
  apply hy.unique
  simp only [Function.comp_def,fullPhase,Beam.action,Pi.one_apply,one_mul,
    inner_sub_left,Pi.add_apply,Pi.smul_apply]
  have he := Equiv.sum_comp (Equiv.subRight (1:Fin (k+1)))
    (fun i => inner ℝ (G.leaving i) (d i))
  rw [Finset.sum_sub_distrib,← he,← Finset.sum_sub_distrib]
  refine HasDerivAt.fun_sum fun i _ => ?_
  rw [show (Equiv.subRight (1:Fin (k+1))) i = previous i from (previous_sub i).symm,
    sub_eq_add_neg,add_comm (inner ℝ _ _)]
  exact (H.leg_first hn i (d (previous i)) (d i)).sub_const (T i)

theorem Located.full_noncritical (H : G.Located R) (hn : 3 ≤ n)
    (hm : ∃ i, G.entering i ≠ G.leaving i) :
    ∃ d : CycleSpace k, fderiv ℝ (G.fullPhase 0) (X,1) d ≠ 0 := by
  let d := fun i => G.entering i - G.leaving i
  refine ⟨(d,0),?_⟩
  rw [H.full_first hn]
  unfold d
  simp only [real_inner_self_eq_norm_sq]
  obtain ⟨i,hi⟩ := hm
  apply ne_of_gt
  apply Finset.sum_pos' (fun _ _ => sq_nonneg _)
  refine ⟨i,Finset.mem_univ _,?_⟩
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hi))

open Metric
theorem Located.full_regular (H : G.Located R) (hn : 3 ≤ n)
    (hm : ∃ i, G.entering i ≠ G.leaving i) :
    ∀ᶠ d in 𝓝[>] (0:ℝ), ∀ x : space n, ∃ δ : ℝ, 0 < δ ∧ ∃ D : CycleSpace k,
      FastPatch.regular (slab δ) (closedBall (X,(1:Fin (k+1) → ℝ)) (3*d))
        (fun w => G.fullPhase (w.1 • w.2 • x)) D := by
  obtain ⟨D,hD⟩ := H.full_noncritical hn hm
  have hg := H.full_analytic hn 1
  have hφ := hg.of_le (show ∞ ≤ ω by simp)
  have hd := (FastPatch.partial_smooth (f:=G.fullPhase) hφ D).continuousAt
  obtain ⟨ε,hε,hu⟩ := Metric.eventually_nhds_iff.mp
    ((hg.eventually (by simp)).and (hd.eventually (eventually_ne_nhds hD)))
  filter_upwards [(eventually_lt_nhds (show 0 < ε/3 by positivity)).filter_mono
    nhdsWithin_le_nhds] with d hd' x
  obtain ⟨r,hr,hr'⟩ := Metric.eventually_nhds_iff.mp
    ((show ContinuousAt (fun t : ℝ => t • x) 0 by fun_prop).eventually
      (show ∀ᶠ z in 𝓝 ((0:ℝ) • x), dist z 0 < ε by rw [zero_smul];exact ball_mem_nhds _ hε))
  have he (w : ℝ × ℝ) (hw : w ∈ slab (r/2)) (v : CycleSpace k)
      (hv : v ∈ closedBall (X,(1:Fin (k+1) → ℝ)) (3*d)) :
      dist (w.1 • w.2 • x,v) ((0:space n),(X,1)) < ε := by
    rw [Prod.dist_eq,max_lt_iff,smul_smul]
    refine ⟨hr' ?_,(mem_closedBall.mp hv).trans_lt (by linarith)⟩
    rw [Real.dist_eq,sub_zero,abs_mul]
    have ha : |w.1| < r/2 := abs_lt.mpr ⟨by linarith [hw.1.1],hw.1.2⟩
    have hb : |w.2| < 2 := abs_lt.mpr hw.2
    calc
      _ < r/2 * 2 := by gcongr
      _ = r := by ring
  refine ⟨r/2,half_pos hr,D,?_,fun w hw v hv => (hu (he w hw v hv)).2⟩
  intro w hw v hv
  exact ((hu (he w hw v hv)).1.of_le (show ∞ ≤ ω by simp)).comp (w,v)
    (f:=fun z : (ℝ × ℝ) × CycleSpace k => (z.1.1 • z.1.2 • x,z.2)) (by fun_prop)

end CornerPlan
end Polygon.Transfer.NormalForm.Sectors
