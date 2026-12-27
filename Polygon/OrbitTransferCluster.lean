import Polygon.OrbitTransferTail
import Polygon.OrbitTransferHeat

/-! # Spectral transfer on the actual polygon chart

Annihilators of the marked heat rows kill every smooth test supported
in a finite frequency interval. Only the original contours are used.
Neither simple eigenvalues nor smooth ordered eigenvalue branches are
required. -/

noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Finset Module Tail OrbitMark
open scoped ContDiff

variable {n : ℕ} [NeZero n] {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] {J : space n →L[ℝ] W}

def roots (hn : 3 ≤ n) (hR : Regular n R) (j : ℕ) (x : space n) :=
  eigen (OrbitFactor.body hn hR x) j

lemma clusters (Z : Contours hn hR J) (L : Dual ℝ (↥(space n) → ℝ))
    (hl : ∀ t, 0 < t → L (Wave.jet n (full hn hR t)) = 0) (i : ℕ) :
    ∀ b ∈ (range (gapCutoff R i)).image (eigen R), ∀ j ≤ n,
      moments n (gapCutoff R i) (roots hn hR) (eigen R) L b j = 0 := by
  let m := gapCutoff R i
  let v := signed n m (roots hn hR) (eigen R) L
  let s := (range m).image (eigen R)
  have hm : LinearMotion m (roots hn hR) (eigen R) := motion hn hR m
  have hs : ∀ b ∈ s, Tendsto (fun t => exp (b*t) * ∑ c ∈ s, packet v n c t)
      atTop (𝓝 0) := by
    intro b hb
    have hb' : b < gapHeight R i := by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      exact lt_of_le_of_lt ((separated_cut R i a).1 (mem_range.mp ha))
        (sub_lt_self _ (gapRadius_pos R))
    have h := (late_jet Z i L b hb').mul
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
      (show ContDiffAt ℝ (n:ℕ) (OrbitFactor.finiteTrace hn hR i t) 0 from
        (Z.disks.estimates.finite i t ht).contDiffAt) t he
    rw [hl t ht,hheat]
    change exp (b*t) * (0 - (4 * π * t) * ∑ c ∈ s, packet v n c t) *
      (t⁻¹ / -(4*π)) = _
    field_simp
    ring
  intro b hb j hj
  have hv := separate s n v hs b hb j hj
  exact (mul_eq_zero.mp hv).resolve_left (div_ne_zero
    (pow_ne_zero _ (by norm_num)) (by positivity))

def Test (hn : 3 ≤ n) (hR : Regular n R) (F : space n → ℝ) : Prop :=
  ∃ (φ : ℝ → ℝ) (c : ℝ), (∀ y > 0, ContDiffAt ℝ (n:ℕ) φ y) ∧ (∀ y > c, φ y = 0) ∧
    ∀ᶠ x in 𝓝 (0:space n), F x = ∑' j, φ (roots hn hR j x)

lemma annihilate (Z : Contours hn hR J) (L : Dual ℝ (↥(space n) → ℝ))
    (hl : ∀ t, 0 < t → L (Wave.jet n (full hn hR t)) = 0)
    {F : space n → ℝ} (hF : ContDiffAt ℝ (n:ℕ) F 0) (ht : Test hn hR F) :
    L (Wave.jet n F) = 0 := by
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
  rw [clusters Z L hl i b hb j (Nat.le_of_lt_succ (mem_range.mp hj)),mul_zero]

end Transfer
end Polygon
