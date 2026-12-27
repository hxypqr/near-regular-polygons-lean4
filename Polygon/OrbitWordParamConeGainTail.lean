import Polygon.OrbitWordParamConeGainExpansion

/-! # Uniform arbitrary polynomial tails in the time of a strict visit -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Cone.Slab
open Real Filter Topology MeasureTheory Set CornerRate Hexagon.Packet Spectral
open scoped ContDiff
variable {T d h t : ℝ} {U : Set Rays} {W : Slab} {C : Cutoff}

theorem profile_tail (hc : Away C) {A : ℕ → Rays → ℂ}
    (ha : ∀ i, ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U, ‖A i z‖ ≤ M) (k j : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ U, ∀ h ∈ Ioc (0:ℝ) 1, ∀ v : ℝ,
      |v|^j * ‖profileSum C (fun i => A i z) k h v‖ ≤ M := by
  choose B hB hb using ha
  choose D hD hd using fun i => inverse_tail hc i j
  refine ⟨∑ i ∈ Finset.range (k+1), D i*B i,
    Finset.sum_nonneg (fun i _ => mul_nonneg (hD _) (hB _)),fun z hz h hh v => ?_⟩
  unfold profileSum
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity : 0 ≤ |v|^j)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hh.1.le,← mul_assoc]
  refine mul_le_mul (hd i v) ?_ (mul_nonneg (pow_nonneg hh.1.le _) (norm_nonneg _)) (hD i)
  exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.1.le hh.2)).trans (hb i z hz)

theorem StrictBand.time_tail (H : StrictBand T d U) (hw : T-d < W.lo)
    (hc : Away C) (j k : ℕ) :
    ∃ M B : ℝ, 0 ≤ M ∧ 0 ≤ B ∧ ∀ z ∈ U, ∀ h ∈ Ioc (0:ℝ) 1, ∀ t : ℝ,
      ‖W.rayBand C z h t‖ ≤ M/(1+|(z.2.1+z.2.2-t)/h|^j) + B*h^(k+1) := by
  obtain ⟨A,B,hB,-,ha,he⟩ := H.transformed hw hc k
  obtain ⟨D,hD,hd⟩ := profile_tail hc ha k 0
  obtain ⟨E,hE,ha'⟩ := profile_tail hc ha k j
  refine ⟨D+E,B,by positivity,hB,fun z hz h hh t => ?_⟩
  let v := (z.2.1+z.2.2-t)/h
  let f := profileSum C (fun i => A i z) k h v
  have hb : ‖f‖ ≤ (D+E)/(1+|v|^j) := by
    have hd' := hd z hz h hh v
    simp only [pow_zero,one_mul] at hd'
    rw [le_div_iff₀ (by positivity),mul_comm,add_mul,one_mul]
    exact add_le_add hd' (ha' z hz h hh v)
  exact (norm_le_norm_sub_add (W.rayBand C z h t) f).trans
    ((add_le_add (he z hz h hh.1 t).2 hb).trans (add_comm ..).le)

private lemma time_weight {j : ℕ} {D M B X u : ℝ} (hu : |u| ≤ D)
    (hh : h ∈ Ioc (0:ℝ) 1) (hB : 0 ≤ B)
    (he : X ≤ M/(1+|u/h|^j) + B*h^(j+1)) :
    (1+|u/h|^j)*X ≤ M + B*(1+D^j) := by
  have hp := hh.1
  refine (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ 1+|u/h|^j)).trans ?_
  rw [mul_add,mul_div_cancel₀ M (by positivity : 1+|u/h|^j ≠ 0),mul_left_comm _ B]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hB)
  rw [add_mul,one_mul,pow_succ,abs_div,abs_of_pos hp,div_pow,
    ← mul_assoc (|u|^j/h^j),div_mul_cancel₀ _ (by positivity)]
  exact add_le_add (by rw [← pow_succ];exact pow_le_one₀ hp.le hh.2)
    ((mul_le_of_le_one_right (by positivity) hh.2).trans (pow_le_pow_left₀ (abs_nonneg u) hu _))


/-- On any bounded interval of sampled times even the remainder is absorbed
into the arbitrary-order off-arrival envelope. -/
theorem StrictBand.time_decay (H : StrictBand T d U) (hw : T-d < W.lo)
    (hc : Away C) (j : ℕ) (L : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z ∈ U, ∀ h ∈ Ioc (0:ℝ) 1, ∀ t : ℝ, |t| ≤ L →
      (1+|(z.2.1+z.2.2-t)/h|^j)*‖W.rayBand C z h t‖ ≤ B := by
  obtain ⟨A,B,hA,hB,he⟩ := H.time_tail hw hc j j
  obtain ⟨D,hD⟩ := H.compact.exists_bound_of_continuousOn
    (show Continuous (fun z : Rays => z.2.1+z.2.2) by fun_prop).continuousOn
  refine ⟨A+B*(1+(|D|+|L|)^j),by positivity,fun z hz h hh t ht => ?_⟩
  have hb : |z.2.1+z.2.2-t| ≤ |D|+|L| :=
    (abs_sub _ _).trans (add_le_add ((Real.norm_eq_abs _).symm.le.trans
      ((hD z hz).trans (le_abs_self _))) (ht.trans (le_abs_self _)))
  exact time_weight hb hh hB (he z hz h hh t)

end Polygon.Transfer.NormalForm.Cone.Slab
