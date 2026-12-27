import Polygon.OrbitTransferBand
import Polygon.TailMarked

/-! # Spectral transfer for unprojected jets of every order

The spectral gap and the marked contour depend on the polygon, while the
order of Taylor expansion is arbitrary. No quotient of the jet space is used.
-/
noncomputable section
namespace Polygon.HeatJetSpan
open Real Filter Topology Finset Module Tail OrbitMark Transfer
open scoped ContDiff

variable {n d : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}

open Wave in
lemma late_jet (hn : 3 ≤ n) (hR : Regular n R) (d : ℕ) (i : ℕ) (L : Dual ℝ (↥(space n) → ℝ))
    (b : ℝ) (hb : b < gapHeight R i) :
    Tendsto (fun t => exp (b*t) *
      (L (jet d (full hn hR t)) - L (jet d (OrbitFactor.finiteTrace hn hR i t))))
      atTop (𝓝 0) := by
  let q (k : ℕ) (t : ℝ) := exp (b*t) •
    (part (full hn hR t) k - part (OrbitFactor.finiteTrace hn hR i t) k)
  have hs : Tendsto (fun t => ∑ k ∈ range (d+1), L (q k t)) atTop
      (𝓝 (∑ _ ∈ range (d+1), (0:ℝ))) := by
    apply tendsto_finsetSum
    intro k _
    have hg : ∀ t, q k t ∈ jets ↥(space n) k := by
      intro t
      apply Submodule.smul_mem
      exact Submodule.sub_mem _ (part_degree _ k) (part_degree _ k)
    have h := apply_limit (d := k) (f := q k) (g := 0) L hg (.const _ 0)
      (fun x => late (marked_contours hn hR) i k x b hb)
    rwa [map_zero] at h
  simpa only [sum_const_zero,q,map_smul,map_sub,smul_eq_mul,← mul_sum,sum_sub_distrib,
    jet,map_sum] using hs

lemma clusters (L : Dual ℝ (↥(space n) → ℝ))
    (hl : ∀ t, 0 < t → L (Wave.jet d (full hn hR t)) = 0) (i : ℕ) :
    ∀ b ∈ (range (gapCutoff R i)).image (eigen R), ∀ j ≤ d,
      moments d (gapCutoff R i) (roots hn hR) (eigen R) L b j = 0 := by
  let m := gapCutoff R i
  let v := signed d m (roots hn hR) (eigen R) L
  let s := (range m).image (eigen R)
  have hm : LinearMotion m (roots hn hR) (eigen R) := motion hn hR m
  have hs : ∀ b ∈ s, Tendsto (fun t => exp (b*t) * ∑ c ∈ s, packet v d c t)
      atTop (𝓝 0) := by
    intro b hb
    have hb' : b < gapHeight R i := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact lt_of_le_of_lt ((separated_cut R i a).1 (mem_range.mp ha))
        (sub_lt_self _ (gapRadius_pos R))
    have h := (late_jet hn hR d i L b hb').mul
      ((tendsto_inv_atTop_zero (𝕜 := ℝ)).div_const (-(4*π)))
    rw [zero_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
    have he : ∀ᶠ x in 𝓝 (0:space n), OrbitFactor.finiteTrace hn hR i t x =
        ∑ j ∈ range m, heatTest t (roots hn hR j x) := by
      apply Eventually.of_forall
      intro x
      simp only [OrbitFactor.finiteTrace,firstHeat,heatTest,roots,m,mul_sum]
    have hheat := observed_heat L hm
      (show ContDiffAt ℝ (d:ℕ) (OrbitFactor.finiteTrace hn hR i t) 0 from
        ((marked_estimates hn hR).finite i t ht).contDiffAt) t he
    rw [hl t ht,hheat]
    change exp (b*t) * (0 - (4 * π * t) * ∑ c ∈ s, packet v d c t) *
      (t⁻¹ / -(4*π)) = _
    field_simp
    ring
  intro b hb j hj
  have hv := separate s d v hs b hb j hj
  exact (mul_eq_zero.mp hv).resolve_left (div_ne_zero
    (pow_ne_zero _ (by norm_num)) (by positivity))

def Test (d : ℕ) (hn : 3 ≤ n) (hR : Regular n R) (F : space n → ℝ) : Prop :=
  ∃ (φ : ℝ → ℝ) (c : ℝ), (∀ y > 0, ContDiffAt ℝ (d:ℕ) φ y) ∧ (∀ y > c, φ y = 0) ∧
    ∀ᶠ x in 𝓝 (0:space n), F x = ∑' j, φ (roots hn hR j x)

lemma annihilate (L : Dual ℝ (↥(space n) → ℝ))
    (hl : ∀ t, 0 < t → L (Wave.jet d (full hn hR t)) = 0)
    {F : space n → ℝ} (hF : ContDiffAt ℝ (d:ℕ) F 0) (ht : Test d hn hR F) :
    L (Wave.jet d F) = 0 := by
  obtain ⟨φ,c,hφ,hc,he⟩ := ht
  obtain ⟨i,hi⟩ := ((gapHeight_cofinal R).eventually (eventually_gt_atTop c)).exists
  have hs : ∀ᶠ x in 𝓝 (0:space n), F x =
      ∑ j ∈ range (gapCutoff R i), φ (roots hn hR j x) := by
    filter_upwards [he,Tail.count hn hR i] with x hx hg
    rw [hx]
    apply tsum_eq_sum
    intro j hj
    exact hc _ (hi.trans ((hg j).mpr (le_of_not_gt (mt mem_range.mpr hj))))
  rw [observed L (roots := roots hn hR) (motion hn hR _) hF (φ := φ)
    (fun j _ => hφ _ ((first_positive R).trans_le (eigen_ordered R (Nat.zero_le j)))) hs]
  apply sum_eq_zero
  intro b hb
  apply sum_eq_zero
  intro j hj
  rw [clusters L hl i b hb j (Nat.le_of_lt_succ (mem_range.mp hj)),mul_zero]

/-- A rescaled band estimate forces the exact power moment to vanish.
Only the degree-d Taylor jets of the normalized heat trace are needed. -/
theorem moment_zero (Λ : Dual ℝ (↥(space n) → ℝ))
    (hz : ∀ t, 0 < t → Λ (Wave.jet d (full hn hR t)) = 0)
    (C : Cutoff) (r k : ℕ) (L amp phase : ℝ) (w : Fin k → ℝ)
    (ξ : Fin k → Dual ℝ ↥(space n))
    (e : Wave.Estimates (C.trace hn hR r d L amp phase) w ξ C.band d (5+(r:ℝ)/2)) :
    Λ (Wave.moment w ξ d) = 0 := by
  apply e.vanish Λ (le_refl d) (fun _ hj h' => (hj.not_gt h').elim)
  filter_upwards [e.smooth,self_mem_nhdsWithin] with h hs hh
  have hp : 0 < h := hh
  have hx : ContDiffAt ℝ (d:ℕ) (fun x : space n => h⁻¹ • x) 0 := by fun_prop
  have hy : ContDiffAt ℝ (d:ℕ) (C.trace hn hR r d L amp phase h) (h⁻¹ • (0:space n)) := by
    rw [smul_zero]
    exact hs.of_le (WithTop.coe_le_coe.mpr le_top)
  apply annihilate Λ hz
  · exact contDiffAt_const.mul (hy.comp _ hx)
  obtain ⟨c,hc⟩ := C.high r d L amp phase hp
  refine ⟨fun y => h^d * C.multiplier r d L amp phase h y,c,
    fun y hy' => contDiffAt_const.mul ((C.smooth_multiplier r d L amp phase hp hy').of_le
      (WithTop.coe_le_coe.mpr le_top)),fun y hy' => by simp only [hc y hy',mul_zero],?_⟩
  apply Eventually.of_forall
  intro x
  simp only [Wave.trial,Cutoff.trace,smul_inv_smul₀ hp.ne',tsum_mul_left]

end Polygon.HeatJetSpan
