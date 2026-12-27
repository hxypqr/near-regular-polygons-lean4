import Polygon.OrbitBandFirstOnly

/-! # The longitudinal component is the only moving endpoint datum needed -/
noncomputable section
namespace Polygon.Transfer.Shear
open OrbitMark
variable {n : ℕ} [NeZero n]

def displacement (L : Leg n) (x : space n) : Plane :=
  unfolded L.finish L.word x - point L.start x

def pairing (L : Leg n) (x : space n) : ℝ :=
  inner ℝ (outgoing L) (fderiv ℝ (displacement L) 0 x)

omit [NeZero n] in
lemma along_line {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : space n → E} (hf : ContDiffAt ℝ 2 f 0) (x : space n) :
    HasDerivAt (fun t : ℝ => f (t • x)) (fderiv ℝ f 0 x) 0 := by
  have hd : HasFDerivAt f (fderiv ℝ f 0) ((0:ℝ) • x) := by
    rw [zero_smul]
    exact (hf.differentiableAt (by norm_num)).hasFDerivAt
  have h := hd.comp_hasDerivAt 0 ((hasDerivAt_id' (0:ℝ)).smul_const x)
  rw [one_smul] at h
  exact h

theorem length_pair (hn : 3 ≤ n) (L : Leg n) (x : space n) :
    L.length 0 * (fderiv ℝ L.length 0 x) = pairing L x := by
  have hm : ContDiffAt ℝ 2 (displacement L) 0 :=
    (unfolded_smooth hn L.finish L.word).sub (point_smooth L.start)
  have he := ((along_line (L.smooth hn) x).pow 2).unique (along_line hm x).norm_sq
  simp only [zero_smul,Nat.cast_ofNat,Nat.reduceSub,pow_one] at he
  change 2 * L.length 0 * (fderiv ℝ L.length 0 x) = 2 * pairing L x at he
  linarith

theorem same_derivative (hn : 3 ≤ n) {L M : Leg n} {d : ℝ} (x : space n)
    (hl : M.length 0 = L.length 0) (hp : pairing M x = pairing L x)
    (h : HasDerivAt (fun s : ℝ => L.length (s • x)) d 0) :
    HasDerivAt (fun s : ℝ => M.length (s • x)) d 0 := by
  have h₁ := length_pair hn M x
  have h₂ := length_pair hn L x
  rw [hl,hp,← h₂] at h₁
  have h₀ : 0 < L.length 0 := norm_pos_iff.mpr (sub_ne_zero.mpr L.nonzero)
  have hh := mul_left_cancel₀ h₀.ne' h₁
  rw [h.unique (along_line (L.smooth hn) x),← hh]
  exact along_line (M.smooth hn) x

end Polygon.Transfer.Shear
