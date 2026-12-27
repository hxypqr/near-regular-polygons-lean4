import Polygon.OrbitShearReflect

/-! A closed billiard with no vertex hits can have a nonalgebraic
base point. After doubling its reflection word the motion is a
translation, so its length squared still belongs to the trace field. -/

noncomputable section
namespace Polygon.Transfer.Shear
open Real Unfolding OrbitMark

variable {n : ℕ} [NeZero n]

def iso (hn : 3 ≤ n) (w : List (Fin n)) : Plane ≃ᵢ Plane where
  toFun := develop w
  invFun := develop w.reverse
  left_inv p := (dist_eq_zero.mp ((develop_dist hn w p (develop w p)).symm.trans
    (dist_self _))).symm
  right_inv p := dist_eq_zero.mp ((develop_dist hn w (develop w.reverse p) p).trans (dist_self _))
  isometry_toFun := isometry_iff_dist_eq.mpr fun p q => by
    have h := (dist_eq_zero.mp ((develop_dist hn w q (develop w q)).symm.trans
      (dist_self _))).symm
    rw [develop_dist hn,h]

lemma axis_two (L : Plane ≃ₗᵢ[ℝ] Plane) {u : Plane} (hu : u ≠ 0) (h : L u = u) (p : Plane) :
    L (L p) = p := by
  have hh : inner ℝ u (L (J u)) = 0 := by
    calc
      _ = inner ℝ (L u) (L (J u)) := by rw [h]
      _ = 0 := by rw [L.inner_map_map,real_inner_comm,J_inner_self]
  have he := resolve_frame u (L (J u))
  rw [hh,zero_smul,zero_add] at he
  have ht := congrArg norm he
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (sq_nonneg _),L.norm_map,J_norm]
    at ht
  have hs := mul_right_cancel₀ (norm_ne_zero_iff.mpr hu) ht
  have hk : L (L (J u)) = J u := by
    rcases le_total 0 (inner ℝ (J u) (L (J u))) with ha|ha
    · rw [abs_of_nonneg ha] at hs
      rw [hs] at he
      have ht := smul_right_injective Plane (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) he
      exact (congrArg L ht.symm).trans ht.symm
    rw [abs_of_nonpos ha] at hs
    rw [neg_eq_iff_eq_neg.mp hs,neg_smul,← smul_neg] at he
    have ht := smul_right_injective Plane (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) he
    rw [← ht,map_neg,← ht,neg_neg]
  have hd := congrArg (fun v => L (L v)) (resolve_frame u p)
  simp only [map_add,map_smul,h,hk] at hd
  rw [resolve_frame] at hd
  exact (smul_right_injective Plane (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)) hd).symm

lemma twice_translate (e : Plane ≃ᵢ Plane) (p : Plane) (hne : e p - p ≠ 0)
    (ht : e (e p) - e p = e p - p) :
    e (e 0) = (2:ℝ) • (e p - p) := by
  let L := e.toRealLinearIsometryEquiv
  let u := e p - p
  have hh (q z : Plane) : L (q-z) = e q - e z := by
    rw [map_sub,show L q = e q - e 0 from rfl,show L z = e z - e 0 from rfl]
    abel
  have hu : L u = u := (hh _ _).trans ht
  have h' : u ≠ 0 := hne
  have ha := axis_two L h' hu (p-0)
  rw [hh,hh,sub_zero] at ha
  rw [two_smul]
  have hb : e (e 0) = e (e p) - p := by
    calc
      _ = e (e p) - (e (e p) - e (e 0)) := by abel
      _ = _ := by rw [ha]
  rw [hb]
  have hs := sub_eq_iff_eq_add.mp ht
  rw [hs]
  abel

theorem period_square (hn : 3 ≤ n) (w : List (Fin n)) (p : Plane)
    (ht : develop w (develop w p) - develop w p = develop w p - p) :
    dist (develop w p) p ^ 2 ∈ ground n := by
  rw [dist_eq_norm]
  by_cases hz : develop w p - p = 0
  · simp [hz]
  have hh := twice_translate (iso hn w) p hz ht
  have hs := (develop_mem hn w (develop_mem hn w (Point.origin n))).square hn
  change develop w (develop w 0) = (2:ℝ) • (develop w p - p) at hh
  rw [hh,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),mul_pow] at hs
  convert! (ground n).div_mem hs (show (2:ℝ)^2 ∈ ground n by norm_num) using 1
  ring

end Polygon.Transfer.Shear
