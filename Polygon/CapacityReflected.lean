import Polygon.CapacityControl

/-! Tangential variation of the unscaled boundary trace evaluated on a
convex graph. Smoothness is imposed only on an interior side patch. -/
noncomputable section
namespace Polygon.Capacity.Side
open Set Metric Filter
open scoped Topology

variable {r d L m : ℝ} {u : ℝ → ℝ → ℝ} {f : ℝ → ℝ}

/-- Boundary reflection data for u. The two vanishing traces are u and
its tangential derivative on the straight side. -/
structure Reflected (u : ℝ → ℝ → ℝ) (r d L : ℝ) : Prop where
  zero : ∀ x ∈ ball edge r, u x 0 = 0
  dx : ∀ y ∈ Icc 0 d, ∀ x ∈ ball edge r, DifferentiableAt ℝ (fun t => u t y) x
  dy : ∀ x ∈ ball edge r, ∀ y ∈ Icc 0 d, DifferentiableAt ℝ (u x) y
  dxy : ∀ x ∈ ball edge r, ∀ y ∈ Icc 0 d,
    DifferentiableAt ℝ (fun z => deriv (fun t => u t z) x) y
  bound : ∀ x ∈ ball edge r, ∀ y ∈ Icc 0 d, |deriv (u x) y| ≤ L
  mixed : ∀ x ∈ ball edge r, ∀ y ∈ Icc 0 d,
    |deriv (fun z => deriv (fun t => u t z) x) y| ≤ L

def trace (u : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) := u x (f x)

lemma Reflected.tangential (h : Reflected u r d L) (x : ℝ) (hx : x ∈ ball edge r) :
    deriv (fun t => u t 0) x = 0 := by
  have he : (fun t => u t 0) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [isOpen_ball.mem_nhds hx] with t ht
    exact h.zero t ht
  rw [he.deriv_eq]
  simp

lemma Reflected.vert (h : Reflected u r d L) {x s t : ℝ} (hx : x ∈ ball edge r)
    (hs : s ∈ Icc 0 d) (ht : t ∈ Icc 0 d) : |u x s - u x t| ≤ L * |s-t| :=
  (convex_Icc (0:ℝ) d).norm_image_sub_le_of_norm_deriv_le (h.dy x hx) (h.bound x hx) ht hs

lemma Reflected.horiz (h : Reflected u r d L) {x y s : ℝ}
    (hx : x ∈ ball edge r) (hy : y ∈ ball edge r) (hs : s ∈ Icc 0 d) :
    |u x s - u y s| ≤ L * |s| * dist x y := by
  have hb (t) (ht : t ∈ ball edge r) : |deriv (fun v => u v s) t| ≤ L * |s| := by
    have h₁ := (convex_Icc (0:ℝ) d).norm_image_sub_le_of_norm_deriv_le
      (h.dxy t ht) (h.mixed t ht) (left_mem_Icc.mpr (hs.1.trans hs.2)) hs
    simpa only [h.tangential t ht,sub_zero,Real.norm_eq_abs] using h₁
  rw [dist_eq_norm_sub]
  exact (convex_ball edge r).norm_image_sub_le_of_norm_deriv_le (h.dx _ hs) hb hy hx

theorem Reflected.control (h : Reflected u r d L) (hL : 0 ≤ L) (hm : 0 ≤ m)
    (hc : Controlled f r m) (hf : ∀ x ∈ ball edge r, f x ∈ Icc 0 d) :
    Controlled (trace u f) r (2*L*m) := by
  constructor
  · intro x hx
    have hs := hf x hx
    have ht := h.vert hx hs (left_mem_Icc.mpr (hs.1.trans hs.2))
    rw [h.zero _ hx,sub_zero,sub_zero] at ht
    exact ht.trans ((mul_le_mul_of_nonneg_left (hc.1 x hx) hL).trans
      (by nlinarith))
  intro x hx y hy
  have h₁ := (h.vert hx (hf x hx) (hf y hy)).trans
    (mul_le_mul_of_nonneg_left (hc.2 x hx y hy) hL)
  have h₂ := (h.horiz hx hy (hf y hy)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc.1 y hy) hL) dist_nonneg)
  exact (abs_sub_le _ (u x (f y)) _).trans ((add_le_add h₁ h₂).trans (le_of_eq (by ring)))

lemma Controlled.deriv_bound (h : Controlled f r m) (hm : 0 ≤ m) {x : ℝ}
    (hx : x ∈ ball edge r) : |deriv f x| ≤ m := by
  rw [← Real.norm_eq_abs]
  apply norm_deriv_le_of_lip' hm
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  rw [← dist_eq_norm_sub y x]
  exact h.2 y hy x hx

end Polygon.Capacity.Side
