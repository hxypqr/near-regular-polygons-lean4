import Polygon.OrbitShearAxisTrim

/-! The inputs for a physical chain are its oblique displacement
after descent and the identification of standard-axis matches.
All reset words and their projections are constructed internally. -/
noncomputable section
namespace Polygon.Transfer.Shear.Axis
open Real Compression
variable {n : ℕ} {U : Target n}

/-- Coordinates in either ordering of the two basic directions. -/
def standard (U : Target n) (v : Fin 2 → ℝ) (k : ℕ) : Prop :=
  ∃ r : Fin 2, |sin (π/n) * v (1-r)| = |U.x| ∧
    |v r + cos (π/n)*v (1-r)| = |U.vert k|

lemma run_law (hn : 5 ≤ n) (hne : n ≠ 6) (hu : U.c = Twist.c n)
    (w : Compression.Chain n) (hw : Normal w.blocks) (hs : 1 ≤ w.scalar.val)
    (j : ℕ) (r : Fin 2) (t : ℕ) (hj : w.blocks[j]? = some (.shear r t)) :
    let R := read hn hne w.coefficients (w.blocks.set j (.shear r 0)) j
    w.square.val = R.P U (t+1:ℕ) ∧
      ∀ k : ℕ, R.Aligned U k (t+1:ℕ) → standard U (vector w.scalar.val w.blocks) k := by
  obtain ⟨a,l,ha,rfl⟩ := split hj
  have hc := w.reduced
  rw [ha] at hc hw
  have hy : 0 < (view hn w.scalar.val a l r).Y :=
    mul_pos (zero_lt_one.trans_le hs) (transverse hn hne a l r t hc hw)
  dsimp only
  rw [read_reset hn hne w a l r t ha hy]
  constructor
  · rw [View.polynomial _ hn hne hy hu, first, second, ← ha, square hn w r]
  · intro k hk
    have h := View.aligned _ hn hne hy hu hk
    rw [first, second, ← ha] at h
    exact ⟨r,h⟩

variable [NeZero n] {A : Piece n → Prop} {copy : ℕ → Leg n → Prop}

/-- Descent to the two adjacent elementary directions. Neither
normalization nor the polynomial isolating each run is required. -/
def Descent (U : Target n) (A : Piece n → Prop) (copy : ℕ → Leg n → Prop) : Prop :=
  ∀ p, A p → ∃ w : Compression.Chain n, w.square.val = p.len^2 ∧
    ∀ k : ℕ, standard U (vector w.scalar.val w.blocks) k → SingleCopy (copy k) p

theorem frames (hn : 5 ≤ n) (hne : n ≠ 6) (hu : U.c = Twist.c n)
    (h : Descent U A copy) : Frames U A copy := by
  refine ⟨read hn hne,fun p hp => ?_⟩
  obtain ⟨w,hw,hid⟩ := h p (not_not.mp hp)
  obtain ⟨z,hz,he,hv⟩ := normalize w
  have hs : z.square.val = p.len^2 := by rw [he,hw]
  have hpos := one_le hn z (hs.symm ▸ pow_pos (p.root hn).1 2)
  refine ⟨z,hs,hz,hpos,fun j r t hj => ?_⟩
  have hrun := run_law hn hne hu z hz hpos j r t hj
  exact ⟨hs.symm.trans hrun.1,fun k hk => hid k (hv ▸ hrun.2 k hk)⟩

end Polygon.Transfer.Shear.Axis
