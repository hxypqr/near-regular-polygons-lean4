import Polygon.OrbitHexWaveFourier
import Polygon.TailMass

/-! The spectrum is compressed to the open unit interval by
v = 1 / (1 + h² λ). The two powers of v supply absolute summability. -/
noncomputable section
namespace Polygon.Hexagon.Packet
open Real Filter Topology OrbitMark Transfer
open scoped ContDiff

def compress (h y : ℝ) := (1+h^2*y)⁻¹

lemma compress_mem {y h : ℝ} (hh : 0 < h) (hy : 0 < y) :
    compress h y ∈ Set.Ioo (0:ℝ) 1 := by
  unfold compress
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (lt_add_of_pos_right _ (by positivity))⟩

lemma squares (K : Body) {h : ℝ} (hh : 0 < h) :
    Summable (fun j => compress h (eigen K j)^2) := by
  refine Summable.of_nonneg_of_le (fun j => sq_nonneg _) ?_ ((Tail.fourth K).mul_left (h^4)⁻¹)
  intro j
  have hp := (first_positive K).trans_le (eigen_ordered K (Nat.zero_le j))
  rw [compress, Tail.invRoot,show (4:ℕ) = 2*2 from rfl,pow_mul h,pow_mul,inv_pow (√_),
    Real.sq_sqrt hp.le,inv_pow,inv_pow,← mul_inv,← mul_pow]
  exact (inv_le_inv₀ (by positivity) (by positivity)).mpr
    (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_left one_pos.le) 2)

def mode (K : Body) (h : ℝ) (k : ℤ) : ℂ :=
  ∑' j, (compress h (eigen K j))^2 • e k (compress h (eigen K j))

lemma interchange (K : Body) {h : ℝ} (hh : 0 < h)
    (c : ℤ → ℂ) (hc : Summable c) :
    ∑' j, (compress h (eigen K j))^2 • (∑' k, c k * e k (compress h (eigen K j))) =
      ∑' k, c k * mode K h k := by
  let v := fun j => compress h (eigen K j)
  let f := fun (k : ℤ) (j : ℕ) => (v j)^2 • (c k * e k (v j))
  have hs : Summable (Function.uncurry f) := by
    have hp := hc.norm.mul_of_nonneg (squares K hh) (fun _ => norm_nonneg _)
      (fun _ => sq_nonneg _)
    apply Summable.of_norm_bounded hp
    rintro ⟨k,j⟩
    simp only [Function.uncurry_apply_pair,f,norm_smul,Real.norm_of_nonneg (sq_nonneg _),
      norm_mul,e_norm,mul_one]
    exact le_of_eq (mul_comm _ _)
  calc
    _ = ∑' j, ∑' k, f k j := by
      apply tsum_congr
      intro j
      simp only [f,v,Complex.real_smul,tsum_mul_left]
    _ = ∑' k, ∑' j, f k j := hs.tsum_comm
    _ = _ := by
      apply tsum_congr
      intro k
      rw [mode,← tsum_mul_left]
      apply tsum_congr
      intro j
      exact (mul_smul_comm _ _ _).symm

structure Envelope (C : Cutoff) (L : ℝ) where
  a : ℝ → ℂ
  p : ℝ → ℝ
  amplitude : Amplitude a
  smooth : ContDiff ℝ ∞ p
  agrees : ∀ h > 0, ∀ y > 0,
    kernel C L h y = compress h y ^ 2 • signal a p h (compress h y)

end Polygon.Hexagon.Packet
