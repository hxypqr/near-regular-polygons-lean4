import Polygon.OrbitRouteWallDecay

/-! # Moving-domain estimates in a fixed neighborhood of the frequency diagonal -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology OrbitMark OrbitFactor Shear Shear.Billiard
open Cone Cone.Slab.Slice MeasureTheory Metric
open scoped ContDiff
variable {n k : ℕ} [NeZero n] {K : Body} {hn : 3 ≤ n} {hK : Regular n K}
    {x : Fin (k+1) → Plane} {w : Fin (k+1) → List (Fin n)}
    {i : Fin (k+1)} {p q r : ℝ}

lemma diagonal_good {d : Plane} (hg : Good d (routeFoci 0 w x i 1 1)) (hp : 0 < p) :
    Good d (routeFoci 0 w x i p p) := by
  refine ⟨hg.1,hg.2.1,hp.ne',hp.ne',?_⟩
  have he : imbalance (routeFoci 0 w x i p p) = p • imbalance (routeFoci 0 w x i 1 1) := by
    simp only [imbalance,routeFoci,p₁,p₂,smul_add,smul_smul,div_eq_mul_inv,one_mul]
  rw [he,real_inner_smul_left]
  exact mul_ne_zero hp.ne' hg.2.2.2.2

lemma Sliding.diagonal (hs : Sliding hn hK x w i 1 1) (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ WallDecay hn hK (x i) r (closedBall (routeFoci 0 w x i p p) r) := by
  obtain ⟨D,ε,δ,hD,hε,_,hh⟩ := hs
  have hg := ((hh 0 (mem_closedBall_self hε.le) x (mem_closedBall_self hε.le)).2
    1 (mem_closedBall_self hε.le) 1 (mem_closedBall_self hε.le)).1
  refine RouteWall.decay (hn:=hn) (hK:=hK) (D:=D) (b:=routeFoci 0 w x i p p) hD
    (diagonal_good hg hp) hε ?_
  intro z hz y hy u hu
  change y ∈ closedBall (x i) ε at hy
  have ht := (hh z hz _ (RouteWall.update_mem (x:=x) (i:=i) hε.le hy)).1 u hu
  simpa only [Function.update_self] using ht

/-- Rapid decay over the moving closed polygon. The first frequency
is in a compact positive band. The second is within d of the first. -/
def MovingWall (hn : 3 ≤ n) (hK : Regular n K) (w : Fin (k+1) → List (Fin n))
    (x : Fin (k+1) → Plane) (i : Fin (k+1)) (l u d : ℝ) :=
  ∀ W V : Slab, ∀ f : Plane → ℂ, ContDiff ℝ ∞ f →
    Function.support f ⊆ closedBall (x i) d →
    ∀ m : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1,
      ∀ z ∈ closedBall (0:space n) d, ∀ y ∈ closedBall x d,
      ∀ p ∈ Icc l u, ∀ q ∈ closedBall p d, ∀ T T' : ℝ,
        ‖∫ a in (body hn hK z).pts, timed W V f T T' h (routeFoci z w y i p q) a‖ ≤ C*h^m

lemma focus_window (hn : 3 ≤ n) (w : Fin (k+1) → List (Fin n)) (x : Fin (k+1) → Plane)
    (i : Fin (k+1)) (p : ℝ) (hr : 0 < r) :
    ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ ∀ z ∈ closedBall (0:space n) d, ∀ y ∈ closedBall x d,
      ∀ a ∈ closedBall p d, ∀ b ∈ closedBall p d,
        routeFoci z w y i a b ∈ closedBall (routeFoci 0 w x i p p) r := by
  have hc : ContinuousAt (RouteGradient.focus w i) (0,x,p,p) := RouteGradient.continuous_focus hn
  obtain ⟨ε,hε,he⟩ := nhds_basis_closedBall.mem_iff.mp (hc.tendsto (closedBall_mem_nhds _ hr))
  refine ⟨min ε r,lt_min hε hr,min_le_right _ _,fun z hz y hy a ha b hb => ?_⟩
  apply he (a:=(z,y,a,b))
  simp only [mem_closedBall,Prod.dist_eq,max_le_iff]
  exact ⟨(mem_closedBall.mp hz).trans (min_le_left ..),(mem_closedBall.mp hy).trans (min_le_left ..),
    (mem_closedBall.mp ha).trans (min_le_left ..),(mem_closedBall.mp hb).trans (min_le_left ..)⟩

theorem Sliding.moving {l : ℝ} (hs : Sliding hn hK x w i 1 1) (hl : 0 < l) (u : ℝ) :
    ∃ d : ℝ, 0 < d ∧ MovingWall hn hK w x i l u d := by
  classical
  choose R hR hu using fun p : Icc l u => hs.diagonal (hl.trans_le p.property.1)
  choose d hd hd' hw using fun p : Icc l u => focus_window hn w x i p.val (hR p)
  let B := fun p : Icc l u => ball p.val (d p / 2)
  obtain ⟨s,hc⟩ := isCompact_Icc.elim_finite_subcover B (fun _ => isOpen_ball)
    (fun a ha => mem_iUnion.mpr ⟨⟨a,ha⟩,mem_ball_self (half_pos (hd ⟨a,ha⟩))⟩)
  have hv : ∀ᶠ r in 𝓝 (0:ℝ), ∀ p ∈ s, r < d p / 2 :=
    (eventually_all_finset s).mpr fun p _ => eventually_lt_nhds (half_pos (hd p))
  obtain ⟨r,hr,hb⟩ := ((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and
    (hv.filter_mono nhdsWithin_le_nhds)).exists
  have hsm (p : s) : r ≤ d p.val := ((hb p.val p.property).trans (half_lt_self (hd p.val))).le
  refine ⟨r,hr,fun W V f hf hsf m => ?_⟩
  choose C hC h using fun p : s => hu p.val W V f hf
    (hsf.trans (closedBall_subset_closedBall ((hsm p).trans (hd' p.val)))) m
  refine ⟨∑ p, C p,Finset.sum_nonneg (fun p _ => hC p),?_⟩
  intro t ht z hz y hy a ha b hba T T'
  obtain ⟨p,hp,hap⟩ := mem_iUnion₂.mp (hc ha)
  let j : s := ⟨p,hp⟩
  have ha' : a ∈ closedBall p.val (d p) :=
    (mem_ball.mp hap).le.trans (half_lt_self (hd p)).le
  have hb' : b ∈ closedBall p.val (d p) := mem_closedBall.mpr (by
    linarith [dist_triangle b a p.val,mem_closedBall.mp hba,mem_ball.mp hap,hb p hp])
  have ha'' := hw p z (closedBall_subset_closedBall (hsm j) hz)
    y (closedBall_subset_closedBall (hsm j) hy) a ha' b hb'
  have he := h j t ht z (closedBall_subset_closedBall ((hsm j).trans (hd' p)) hz) _ ha'' T T'
  exact he.trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=C) (fun p _ => hC p) (Finset.mem_univ j)) (pow_nonneg ht.1.le _))

theorem HasVariation.wall {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {l : ℝ}
    (hr : 0 < r) (hx : ∀ i, x i ∈ outerRegion n (body hn hK 0) r)
    (hv : HasVariation (body hn hK 0) x w) (hw : timedChoice e x T w)
    (ht : ∀ i, 0 < T i) (hl : 0 < l) (u : ℝ) :
    ∃ (i : Fin (k+1)) (d : ℝ), 0 < d ∧ MovingWall hn hK w x i l u d := by
  obtain ⟨i,hs⟩ := hv.uniform hr hx hw ht
  exact ⟨i,hs.moving hl u⟩

end Polygon.Transfer.NormalForm.Sectors
