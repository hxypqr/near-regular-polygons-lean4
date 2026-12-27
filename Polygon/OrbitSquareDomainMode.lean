import Polygon.OrbitSquareDomainBase
import Polygon.CapacityLipRealization
import Polygon.TailPhysicalSpace

/-! Zero extension of the separated waves is globally Lipschitz. -/

noncomputable section
namespace Polygon.Square.Domain
open MeasureTheory Set Real Tangential Tail.Physical Capacity.Dirichlet
open scoped NNReal

variable {R : Body}

private def clipped (m : ℕ) (x : ℝ) : ℝ :=
  sin (m * π * min (max x 0) 1)

private lemma clipped_in (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    clipped m x = sin (m * π * x) := by
  rw [clipped, max_eq_left hx.1, min_eq_left hx.2]

private lemma clipped_out (m : ℕ) {x : ℝ} (hx : x ∉ Icc (0:ℝ) 1) :
    clipped m x = 0 := by
  by_cases h : 0 ≤ x
  · have h' : 1 ≤ x := le_of_not_ge (fun h' => hx ⟨h,h'⟩)
    rw [clipped, max_eq_left h, min_eq_right h', mul_one, Real.sin_nat_mul_pi]
  · rw [clipped, max_eq_right (le_of_not_ge h), min_eq_left zero_le_one, mul_zero, Real.sin_zero]

private lemma scaled {f : Plane → ℝ} {c : ℝ≥0} (hf : LipschitzWith c f) (a : ℝ) :
    LipschitzWith (‖a‖₊ * c) (fun p => a * f p) := by
  rw [lipschitzWith_iff_norm_sub_le] at hf ⊢
  intro p q
  rw [← mul_sub, norm_mul, NNReal.coe_mul, coe_nnnorm, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hf p q) (norm_nonneg _)

private lemma clipped_face (a : ℝ) (m : ℕ) :
    ∃ c : ℝ≥0, LipschitzWith c (fun p => clipped m (face a p + 1/2)) := by
  have hf : LipschitzWith ‖(face a).toContinuousLinearMap‖₊ (fun p => face a p + 1/2) := by
    rw [lipschitzWith_iff_norm_sub_le]
    intro p q
    rw [add_sub_add_right_eq_sub, ← map_sub]
    exact (face a).toContinuousLinearMap.le_opNorm _
  exact ⟨_,Real.lipschitzWith_sin.comp (scaled ((hf.max_const 0).min_const 1) (m*π))⟩

private lemma product {f g : Plane → ℝ} {c d : ℝ≥0} (hf : LipschitzWith c f)
    (hg : LipschitzWith d g) (hfb : ∀ p, ‖f p‖ ≤ 1) (hgb : ∀ p, ‖g p‖ ≤ 1) :
    LipschitzWith (c+d) (fun p => f p * g p) := by
  rw [lipschitzWith_iff_norm_sub_le] at hf hg ⊢
  intro p q
  rw [show f p*g p-f q*g q = (f p-f q)*g p + f q*(g p-g q) by ring, NNReal.coe_add, add_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hgb _)).trans (hf _ _)
  · rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hfb _)).trans (hg _ _)

theorem wave_lipschitz (hR : Regular 4 R) (m n : ℕ) :
    ∃ c : ℝ≥0, LipschitzWith c (R.pts.indicator (wave m n)) := by
  have eq : R.pts.indicator (wave m n) =
      fun p => 2 * (clipped m (X p) * clipped n (Y p)) := by
    funext p
    by_cases hp : p ∈ R.pts
    · obtain ⟨hx,hy⟩ := (mem_iff hR p).mp hp
      rw [indicator_of_mem hp, clipped_in m hx, clipped_in n hy, wave, mul_assoc]
    rw [indicator_of_notMem hp]
    rw [mem_iff hR] at hp
    by_cases hx : X p ∈ Icc (0:ℝ) 1
    · rw [clipped_out n (fun hy => hp ⟨hx,hy⟩), mul_zero, mul_zero]
    · rw [clipped_out m hx, zero_mul, mul_zero]
  rw [eq]
  obtain ⟨c,hc⟩ := clipped_face (π/4) m
  obtain ⟨d,hd⟩ := clipped_face (π/4+π/2) n
  have b (k : ℕ) (x : ℝ) : ‖clipped k x‖ ≤ 1 := by
    rw [Real.norm_eq_abs]
    exact abs_sin_le_one _
  exact ⟨_,scaled (product hc hd (fun _ => b _ _) (fun _ => b _ _)) 2⟩

lemma mode_exists (hR : Regular 4 R) (m n : ℕ) :
    ∃ w : H R, ⇑(embed R w) =ᵐ[volume] R.pts.indicator (wave m n) := by
  obtain ⟨_,hl⟩ := wave_lipschitz hR m n
  obtain ⟨w,hw⟩ := realize_lip (A:=R) hl (fun x hx => indicator_of_notMem hx _)
  exact ⟨⟨w,pair_mem _⟩,hw⟩

def mode (hR : Regular 4 R) (m n : ℕ) : H R := (mode_exists hR m n).choose

theorem mode_embed (hR : Regular 4 R) (m n : ℕ) :
    ⇑(embed R (mode hR m n)) =ᵐ[volume] R.pts.indicator (wave m n) :=
  (mode_exists hR m n).choose_spec

end Polygon.Square.Domain
