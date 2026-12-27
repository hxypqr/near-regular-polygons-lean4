import Polygon.CapacityVertical

/-! A squared gradient field in side coordinates. Bounded first
derivatives of the two gradient components give the uniform modulus in
the normal direction. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Filter
open scoped Topology

def squared (J : ℝ) (X Y : ℝ → ℝ → ℝ) (x y : ℝ) :=
  J * ((X x y)^2 + (Y x y)^2)

variable {L d a b : ℝ} {u : ℝ → ℝ}

structure Vertical (u : ℝ → ℝ) (d L : ℝ) : Prop where
  diff : ∀ y ∈ Icc 0 d, DifferentiableAt ℝ u y
  bounded : ∀ y ∈ Icc 0 d, |u y| ≤ L
  derivative : ∀ y ∈ Icc 0 d, |deriv u y| ≤ L

lemma Vertical.square_diff (h : Vertical u d L) {y : ℝ} (hy : y ∈ Icc 0 d) :
    |(u y)^2 - (u 0)^2| ≤ L * y * (L+L) := by
  have hz : (0:ℝ) ∈ Icc 0 d := left_mem_Icc.mpr (hy.1.trans hy.2)
  have h₁ := (convex_Icc (0:ℝ) d).norm_image_sub_le_of_norm_deriv_le
    h.diff h.derivative hz hy
  rw [sub_zero,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hy.1] at h₁
  have h₂ := (abs_add_le _ _).trans (add_le_add (h.bounded _ hy) (h.bounded _ hz))
  rw [sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul h₁ h₂ (abs_nonneg _) ((abs_nonneg _).trans h₁)

structure Gradients (J : ℕ → ℝ) (X Y : ℕ → ℝ → ℝ → ℝ) (q : ℝ → ℝ) (a b : ℝ) : Prop where
  cont : ∀ᶠ i in atTop, Continuous (Function.uncurry (X i)) ∧ Continuous (Function.uncurry (Y i))
  tangential : ∀ᶠ i in atTop, ∀ x ∈ Icc a b, X i x 0 = 0
  normal : TendstoUniformlyOn (fun i x => J i * (Y i x 0)^2) q atTop (Icc a b)
  bound : ∃ d L : ℝ, 0 < d ∧ 0 < L ∧ ∀ᶠ i in atTop, |J i| ≤ L ∧
    ∀ x ∈ Icc a b, Vertical (X i x) d L ∧ Vertical (Y i x) d L

theorem Gradients.field {J : ℕ → ℝ} {X Y : ℕ → ℝ → ℝ → ℝ} {q : ℝ → ℝ}
    (h : Gradients J X Y q a b) :
    Field (fun i => squared (J i) (X i) (Y i)) q a b where
  cont := by
    filter_upwards [h.cont] with i hi
    exact continuous_const.mul ((hi.1.pow 2).add (hi.2.pow 2))
  base := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [h.tangential,Metric.tendstoUniformlyOn_iff.mp h.normal ε hε] with i hi hu
    intro x hx
    simpa only [squared,hi x hx,zero_pow (show 2 ≠ 0 by decide),zero_add] using hu x hx
  vertical := by
    intro ε hε
    obtain ⟨d,L,hd,hL,hb⟩ := h.bound
    let A := 4 * L^3
    have hA : 0 < A := by unfold A; positivity
    refine ⟨min d ((ε/2)/A),by positivity,?_⟩
    filter_upwards [hb] with i hi
    intro x hx y hy
    have hdy : y ∈ Icc 0 d := ⟨hy.1,hy.2.trans (min_le_left ..)⟩
    have hh := add_le_add ((hi.2 x hx).1.square_diff hdy) ((hi.2 x hx).2.square_diff hdy)
    have hu := (abs_add_le _ _).trans hh
    have hv := mul_le_mul hi.1 hu (abs_nonneg _) hL.le
    rw [squared,squared,← mul_sub,add_sub_add_comm,abs_mul]
    refine hv.trans_lt ?_
    have hk := (le_div_iff₀ hA).mp (hy.2.trans (min_le_right ..))
    exact lt_of_eq_of_lt (show _ = y*A by unfold A; ring) (hk.trans_lt (half_lt_self hε))

end Polygon.Capacity.Side
