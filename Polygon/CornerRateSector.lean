import Polygon.CornerRateFan
import Polygon.CornerRateTrapezoid
import Polygon.Reference

/-! Sector decomposition by the largest normalized supporting
functional when all heights are positive. -/

noncomputable section
namespace Polygon.CornerRate
open Real Set Filter Tangential MeasureTheory

variable {n : ℕ} {h : ℝ → ℝ}

def score (h : ℝ → ℝ) (i : Fin n) := (h (normal i))⁻¹ • face (normal i)

lemma score_def (h : ℝ → ℝ) (i : Fin n) (x : Plane) :
    score h i x = face (normal i) x / h (normal i) := by
  simp [score,div_eq_mul_inv,mul_comm]

def sector (h : ℝ → ℝ) (i : Fin n) : Set Plane :=
  {x | score h i x ∈ Ioc 0 1 ∧ ∀ j : Fin n, score h j x ≤ score h i x}

lemma score_inj (hn : 3 ≤ n) (hp : ∀ i : Fin n, 0 < h (normal i)) :
    Function.Injective (fun i : Fin n => score h i) := by
  intro i j hij
  have h₁ := LinearMap.congr_fun hij (ray 1 (normal i))
  have h₂ := LinearMap.congr_fun hij (ray 1 (normal j))
  rw [score_def,score_def,Tangential.eval,Tangential.eval,
    sub_self,cos_zero,one_mul,one_mul,div_eq_div_iff (hp i).ne' (hp j).ne',one_mul,
    show cos (normal j - normal i) = cos (normal i - normal j) by rw [← neg_sub,cos_neg]] at h₁
  rw [score_def,score_def,Tangential.eval,Tangential.eval,
    sub_self,cos_zero,one_mul,one_mul,div_eq_div_iff (hp i).ne' (hp j).ne',one_mul] at h₂
  have he : cos (normal i - normal j) = 1 := by
    apply mul_right_cancel₀ (add_pos (hp i) (hp j)).ne'
    linarith only [h₁,h₂]
  obtain ⟨z,hz⟩ := (cos_eq_one_iff _).mp he
  have ht := (turn_mem hn).1
  have hi := (mul_lt_mul_of_pos_right (by exact_mod_cast i.isLt : (i.val:ℝ)<n) ht).trans_eq
    (turn_mul hn)
  have hj := (mul_lt_mul_of_pos_right (by exact_mod_cast j.isLt : (j.val:ℝ)<n) ht).trans_eq
    (turn_mul hn)
  unfold normal at hz
  have hz0 : z = 0 := by
    rcases lt_trichotomy z 0 with h|h|h
    · have h' : (z:ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      nlinarith [show 0 ≤ (i.val:ℝ)*turn n by positivity,pi_pos]
    · exact h
    · have h' : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
      nlinarith [show 0 ≤ (j.val:ℝ)*turn n by positivity,pi_pos]
  rw [hz0,Int.cast_zero,zero_mul] at hz
  have he : (i.val:ℝ)*turn n = j.val*turn n := by linarith
  exact Fin.ext (by exact_mod_cast mul_right_cancel₀ ht.ne' he)

lemma sector_aeDisjoint (hn : 3 ≤ n) (hp : ∀ i : Fin n, 0 < h (normal i))
    {i j : Fin n} (hij : i ≠ j) : AEDisjoint volume (sector h i) (sector h j) := by
  have hne : score h i - score h j ≠ 0 := sub_ne_zero.mpr ((score_inj hn hp).ne hij)
  apply measure_mono_null _ (Measure.addHaar_submodule volume
    (LinearMap.ker (score h i - score h j)) (mt LinearMap.ker_eq_top.mp hne))
  intro x hx
  rw [SetLike.mem_coe,LinearMap.mem_ker,LinearMap.sub_apply]
  exact sub_eq_zero.mpr (le_antisymm (hx.2.2 i) (hx.1.2 j))

lemma face_positive (hn : 3 ≤ n) {x : Plane} (hx : x ≠ 0) :
    ∃ i : Fin n, 0 < face (normal i) x := by
  by_contra! h
  obtain ⟨K,hK⟩ := exists_regular hn
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp K.compact.isBounded
  have hp : 0 < ‖x‖ := norm_pos_iff.mpr hx
  let r := (|R|+1)/‖x‖
  have hr : 0 < r := by unfold r; positivity
  have hm : r • x ∈ K.pts := by
    rw [regular_shape hn hK]
    intro i
    rw [map_smul,smul_eq_mul]
    exact (mul_nonpos_of_nonneg_of_nonpos hr.le (h i)).trans (geom hn).2.2.2.le
  have hle := hR _ hm
  rw [norm_smul,Real.norm_of_nonneg hr.le,show r*‖x‖ = |R|+1 from div_mul_cancel₀ _ hp.ne'] at hle
  linarith [le_abs_self R]

lemma sector_cover (hn : 3 ≤ n) (hp : ∀ i : Fin n, 0 < h (normal i)) :
    shape n h =ᵐ[volume] ⋃ i : Fin n, sector h i := by
  have hne : ∀ᵐ x : Plane ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  filter_upwards [hne] with x hx
  apply propext
  change x ∈ shape n h ↔ x ∈ ⋃ i : Fin n, sector h i
  rw [mem_iUnion]
  constructor
  · intro hm
    obtain ⟨j,hj⟩ := face_positive hn hx
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin n => score h i x)
      ⟨j,Finset.mem_univ _⟩
    refine ⟨i,⟨?_,?_⟩,fun k => hi k (Finset.mem_univ _)⟩
    · refine lt_of_lt_of_le ?_ (hi j (Finset.mem_univ _))
      rw [score_def]
      exact div_pos hj (hp j)
    · rw [score_def,div_le_one (hp i)]
      exact hm i
  · rintro ⟨i,hx⟩ j
    have hj := (hx.2 j).trans hx.1.2
    rwa [score_def,div_le_one (hp j)] at hj

end Polygon.CornerRate
