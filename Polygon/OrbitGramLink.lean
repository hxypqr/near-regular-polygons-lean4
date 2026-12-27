import Polygon.OrbitSpatialExactPositive
import Polygon.OrbitGramSquare

/-! # Positive transverse weights in the physical ray frame

A direct link gives one squared jump. A strict corner gives two
independent end terms, and forces a zero of every null vector. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


def wt (r s z : ℝ) := 2*r / (√(s^2+z^2)+s)

lemma wt_pos {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (z : ℝ) : 0 < wt r s z :=
  div_pos (by positivity) (add_pos_of_nonneg_of_pos (sqrt_nonneg _) hs)

lemma wt_exact (r : ℝ) {s : ℝ} (hs : 0 < s) (z : ℝ) :
    wt r s z * z * z = 2*(r*√(s^2+z^2) - r*s) := by
  have h := Real.sq_sqrt (show 0 ≤ s^2+z^2 by positivity)
  unfold wt
  field_simp
  linear_combination -r*h

lemma wt_smooth {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    {d : D} {r s z : D → ℝ} (hr : ContDiffAt ℝ ω r d) (hs : ContDiffAt ℝ ω s d)
    (hz : ContDiffAt ℝ ω z d) (hp : 0 < s d) :
    ContDiffAt ℝ ω (fun v => wt (r v) (s v) (z v)) d :=
  (contDiffAt_const.mul hr).div
    ((((hs.pow 2).add (hz.pow 2)).sqrt (by dsimp; positivity)).add hs)
    (add_pos_of_nonneg_of_pos (sqrt_nonneg _) hp).ne'

def beforeGap (e : Fin (k+1) → Fin n) (X : Fin (k+1) → Plane) (u : Samples k) (i : Fin (k+1)) :=
  dist (X (previous i)) (tip (e i+1)) - u (previous i)

def afterGap (e : Fin (k+1) → Fin n) (X : Fin (k+1) → Plane) (u : Samples k) (i : Fin (k+1)) :=
  dist (X i) (tip (e i+1)) + u i

def straightGap (T u : Samples k) (i : Fin (k+1)) := T i + u i - u (previous i)

def Spaced (G : CornerPlan e T X) (u : Samples k) : Prop :=
  ∀ i, (i ∈ G.cuts → 0 < beforeGap e X u i ∧ 0 < afterGap e X u i) ∧
    (i ∉ G.cuts → 0 < straightGap T u i)

lemma Located.spaced (H : G.Located R) : G.Spaced 0 := by
  intro i
  constructor
  · intro _
    simp only [beforeGap,afterGap,Pi.zero_apply,sub_zero,add_zero]
    exact ⟨dist_pos.mpr (H.off _ _),dist_pos.mpr (H.off _ _)⟩
  · intro hi
    simpa [straightGap] using (H.link i hi).forget.data.1

lemma Spaced.near (h : G.Spaced u) : ∀ᶠ u' in 𝓝 u, G.Spaced u' := by
  unfold Spaced
  refine eventually_all.mpr fun i => ?_
  by_cases hi : i ∈ G.cuts
  · have ha : Continuous (fun v => beforeGap e X v i) := by unfold beforeGap; fun_prop
    have hb : Continuous (fun v => afterGap e X v i) := by unfold afterGap; fun_prop
    filter_upwards [ha.continuousAt.eventually (lt_mem_nhds ((h i).1 hi).1),
      hb.continuousAt.eventually (lt_mem_nhds ((h i).1 hi).2)] with v hv hv'
    exact ⟨fun _ => ⟨hv,hv'⟩,fun hn => (hn hi).elim⟩
  have ha : Continuous (fun v => straightGap T v i) := by unfold straightGap; fun_prop
  filter_upwards [ha.continuousAt.eventually (lt_mem_nhds ((h i).2 hi))] with v hv
  exact ⟨fun hn => (hi hn).elim,fun _ => hv⟩

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

