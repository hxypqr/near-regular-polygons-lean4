import Polygon.Basic

/-! A quadratic local error disappears after subdivision. -/

noncomputable section
namespace Polygon.CornerRate
open Filter Topology

lemma mesh_bound {s L C : ℝ} {f : ℝ → ℝ} (hs : 0 < s)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ s → f x ≤ f y + (y-x)*L + (y-x)^2*C)
    (n : ℕ) (hn : 0 < n) :
    f 0 ≤ f s + s*L + (s^2*C)/(n:ℝ) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let d := s/(n:ℝ)
  have hd : 0 < d := div_pos hs hn'
  have he : n*d = s := mul_div_cancel₀ _ hn'.ne'
  have hi (k : ℕ) (hk : k ≤ n) :
      f 0 ≤ f (k*d) + k*d*L + k*d^2*C := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hle : (k:ℝ)*d ≤ (k+1:ℕ)*d := by gcongr; omega
      have hle' : ((k+1:ℕ):ℝ)*d ≤ s :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hk : ((k+1:ℕ):ℝ) ≤ n) hd.le).trans_eq he
      have hstep := h _ _ (by positivity : 0 ≤ (k:ℝ)*d) hle hle'
      push_cast at hstep ⊢
      linarith only [hstep,ih (by omega)]
  have hh := hi n le_rfl
  rw [he,show (n:ℝ)*d^2*C = s^2*C/n by unfold d; field_simp] at hh
  exact hh

lemma mesh_limit {s L C : ℝ} {f : ℝ → ℝ} (hs : 0 < s)
    (h : ∀ x y, 0 ≤ x → x ≤ y → y ≤ s → f x ≤ f y + (y-x)*L + (y-x)^2*C) :
    f 0 ≤ f s + s*L := by
  have ht := (tendsto_const_nhds (x:=s^2*C)).div_atTop
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  have hf := ht.const_add (f s+s*L)
  rw [add_zero] at hf
  exact ge_of_tendsto hf ((eventually_gt_atTop (0:ℕ)).mono fun n hn => mesh_bound hs h n hn)

end Polygon.CornerRate
