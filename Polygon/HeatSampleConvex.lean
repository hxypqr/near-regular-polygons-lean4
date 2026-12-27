import Polygon.HeatSampleOrders
import Polygon.HeatCutPhysical

/-! # Metric estimates for cuts from an enclosing polygon

The loss controls the distance from the competitor to its enclosing
polygon. Invariant differences control the distance between the polygons.
Only the former step needs the strict inequality on the cut exponent. -/
noncomputable section
namespace Polygon
open Metric Filter Topology OrbitMark OrbitFactor
variable {n : ℕ} {R : Body} {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The first body has n sides. The second may be any nearby planar convex body. -/
def LocalConvexHeat (n : ℕ) (R : Body) (u : κ → ℝ) (α : ℝ) : Prop :=
  ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ P K : Body, NGon n P → gap P R < r → gap K R < r →
    ∀ δ : ℝ, 0 ≤ δ → δ ≤ r → heatError u P K ≤ δ → gap P K ≤ C * δ^α

namespace HeatSample
variable [NeZero n]

theorem outer_close (hn : 3 ≤ n) (hR : Regular n R) {r : ℝ} (hr : 0 < r) :
    ∃ s > 0, ∀ K, gap K R < s → gap (Contact.Q hn hR K) R < r := by
  by_contra! h
  choose K hk hbad using fun i : ℕ => h (step i) (step_pos i)
  have hq := Contact.Q_close hn hR (approaches_of_lt hk)
  unfold Approaches at hq
  obtain ⟨i,hi⟩ := (hq.eventually (gt_mem_nhds hr)).exists
  exact (hbad i).not_gt hi

omit [NeZero n] in
theorem add_cut (P Q K : Body) :
    gap P K ≤ gap P Q + hausdorffDist Q.pts K.pts := by
  obtain ⟨e,he⟩ := gap_attained P Q
  have ht := hausdorffEDist_ne_top_of_nonempty_of_bounded (P.nonempty.image e)
    Q.nonempty (P.compact.image e.continuous).isBounded Q.compact.isBounded
  exact (gap_le P K e).trans ((hausdorffDist_triangle ht).trans
    (add_le_add_left he.le _))

theorem cost_power {α x y b δ M C L : ℝ} (ha : Exponent n α)
    (hx : 0 ≤ x) (hb : 0 ≤ b) (hd : 0 ≤ δ) (hd' : δ ≤ 1)
    (hM : 0 < M) (hC : 0 < C) (hL : 0 < L)
    (hp : x^n ≤ M * (C*δ)) (hk : y ≤ L*b^α) (hc : b ≤ C*δ) :
    x + y ≤ ((M*C)^(1/(n:ℝ)) + L*C^α)*δ^α := by
  have hn' : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [add_mul]
  apply add_le_add
  · rw [← mul_assoc] at hp
    have he := Real.rpow_le_rpow (pow_nonneg hx n) hp (by positivity : 0 ≤ 1/(n:ℝ))
    rw [Real.mul_rpow (mul_pos hM hC).le hd,one_div,
      Real.pow_rpow_inv_natCast hx (NeZero.ne n),← one_div] at he
    refine he.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases hd.eq_or_lt with h|h
    · rw [← h,Real.zero_rpow (by positivity : 1/(n:ℝ) ≠ 0),Real.zero_rpow ha.1.ne']
    exact Real.rpow_le_rpow_of_exponent_ge h hd' ha.2.1
  · rw [mul_assoc,← Real.mul_rpow hC.le hd]
    exact hk.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hb hc ha.1.le) hL.le)

set_option maxHeartbeats 900000 in
theorem convex_of_cost (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι) (u : κ → ℝ)
    (cost : ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ P K : Body, NGon n P → gap P R < r → gap K R < r →
      loss (Contact.Q hn hR) K + ‖coord hn R A.p (Contact.Q hn hR K) - coord hn R A.p P‖ ≤
        C * heatError u P K) {α : ℝ} (ha : Exponent n α) :
    LocalConvexHeat n R u α := by
  obtain ⟨r,C,hr,hC,hc⟩ := cost
  obtain ⟨s,L,hs,hL,hcut⟩ := physical_sector_cost hn hR ha.1 ha.2.2
  obtain ⟨M,hM,hm⟩ := polygon_gap hn hR A
  have hu : ∀ᶠ x in 𝓝 (0:space n), ‖x‖ ≤ 1/2 := by
    simpa [mem_closedBall] using
      (show ∀ᶠ x in 𝓝 (0:space n), x ∈ closedBall (0:space n) (1/2) from
        closedBall_mem_nhds _ (by norm_num))
  obtain ⟨b,hb,hsml⟩ := close_mark hn hR hu
  let d := min b (marking hn hR).r
  have hd : 0 < d := lt_min hb (marking hn hR).pos
  obtain ⟨a,haa,hq⟩ := outer_close hn hR hd
  refine ⟨min (min r d) (min (min s a) 1),(M*C)^(1/(n:ℝ)) + L*C^α,
    lt_min (lt_min hr hd) (lt_min (lt_min hs haa) one_pos),by positivity,?_⟩
  intro P K hP hp hk δ hδ hd' he
  obtain ⟨hrp,hp'⟩ := lt_min_iff.mp (lt_min_iff.mp hp).1
  obtain ⟨hbp,hdp⟩ := lt_min_iff.mp hp'
  obtain ⟨hsk,hak⟩ := lt_min_iff.mp (lt_min_iff.mp (lt_min_iff.mp hk).2).1
  obtain ⟨hbq,hdq⟩ := lt_min_iff.mp (hq K hak)
  have hK := Contact.Q_polygon hn hR K
  have hg := hm _ _ hP hK hdp hdq (hsml _ hK hbq) (hsml P hP hbp)
  have ht := (hc P K hP hrp (lt_min_iff.mp (lt_min_iff.mp hk).1).1).trans
    (mul_le_mul_of_nonneg_left he hC.le)
  have hl : 0 ≤ loss (Contact.Q hn hR) K := sub_nonneg.mpr
    (eigen_mono (Contact.Q_encloses hn hR K) 0 (Trials.exists_admissible _ _))
  refine (add_cut P (Contact.Q hn hR K) K).trans
    (cost_power ha (gap_nonneg _ _) hl hδ
      (le_min_iff.mp (le_min_iff.mp hd').2).2 hM hC hL ?_ (hcut K hsk)
      ((le_add_of_nonneg_right (norm_nonneg _)).trans ht))
  exact hg.trans (mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left hl).trans ht) hM.le)

end HeatSample
end Polygon
