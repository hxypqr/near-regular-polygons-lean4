import Polygon.OrbitWordParamJacobian

/-! # Morse reduction at an anchored critical point, with the full volume factor -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
open Hexagon.Packet.Quadratic (multiplier multiplier_zero coeff coeff_pos)

def cuts (s : Arms m) (x : V m) : Arms m := fun i => s i + left x i

def heights (x : V m) : Arms m := fun i => x (.inl i)

def frequency (p : ℝ) (x : V m) : Arms m := fun i => p + (Fin.cons 0 (fun k : Fin m => x (.inr (.inr k))) : Arms m) i

def scales (l s : Arms m) (p : ℝ) (i : Fin (m+1)) (x : V m) :=
  multiplier (l i) (cuts s x i) (frequency p x i) (frequency p x (i+1)) (heights x i)

variable {l s T : Arms m} {p : ℝ}

lemma cuts_zero (s : Arms m) : cuts s 0 = s := by
  ext i; simp [cuts,left_zero]

lemma heights_zero : heights (0:V m) = 0 := by
  rfl

lemma frequency_zero (p : ℝ) : frequency p (0:V m) = fun _ => p := by
  ext i;cases i using Fin.cases <;> simp [frequency]

lemma scales_zero (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (p : ℝ) (i : Fin (m+1)) :
    scales l s p i 0 = √(transverse (l i) (s i) p) := by
  rw [scales,cuts_zero,frequency_zero,heights_zero,Pi.zero_apply]
  exact multiplier_zero p (hs i)

lemma cuts_smooth (s : Arms m) (i : Fin (m+1)) : ContDiff ℝ ∞ (fun x => cuts s x i) := by
  exact contDiff_const.add (left_smooth i)

lemma freq_smooth (p : ℝ) (i : Fin (m+1)) : ContDiff ℝ ∞ (fun x => frequency p x i) := by
  cases i using Fin.cases <;> simp [frequency] <;> fun_prop

lemma heights_smooth (i : Fin (m+1)) : ContDiff ℝ ∞ (fun x => heights x i) := by
  unfold heights;fun_prop

lemma coeff_smooth {f g : V m → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : 0 < f 0) : ContDiffAt ℝ ∞ (fun x => Hexagon.Packet.Quadratic.coeff (f x) (g x)) 0 := by
  have ha : 0 < f 0 ^ 2 + g 0 ^ 2 := by positivity
  exact ((((hf.pow 2).add (hg.pow 2)).contDiffAt.sqrt ha.ne').add hf.contDiffAt).inv
    (by dsimp;positivity)

lemma scales_smooth (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) (i : Fin (m+1)) :
    ContDiffAt ℝ ∞ (scales l s p i) 0 := by
  have ha := coeff_smooth (cuts_smooth s i) (heights_smooth i)
    (by rw [cuts_zero];exact (hs i).1)
  have hb := coeff_smooth (contDiff_const.sub (cuts_smooth s i)) (heights_smooth i)
    (show 0 < l i - cuts s 0 i by rw [cuts_zero];exact sub_pos.mpr (hs i).2)
  apply (contDiffAt_const.mul ((((freq_smooth p i).contDiffAt).mul ha).add
    (((freq_smooth p (i+1)).contDiffAt).mul hb))).sqrt
  rw [cuts_zero,heights_zero,frequency_zero]
  have ha' := coeff_pos (hs i).1 ((0:Arms m) i)
  have hb' := coeff_pos (sub_pos.mpr (hs i).2) ((0:Arms m) i)
  positivity

lemma transform_eq_normal (h₀ : ∀ i : Fin m, defect l T s i.succ = 0)
    (p : ℝ) (x : V m) :
    transform (scales l s p) x =
      normalCoords l T (cuts s x) (heights x) (frequency p x) := by
  have ha (i : Fin m) : defect l T (cuts s x) i.succ = delta x i := by
    have h := h₀ i
    have hh : i.succ-1 = i.castSucc := by rw [← Fin.coeSucc_eq_succ,add_sub_cancel_right]
    simp only [defect,hh,cuts] at h ⊢
    rw [show left x i.succ = x (.inr (.inl i)) by simp [left],delta]
    linarith
  have hb (i : Fin m) : frequency p x i.succ - frequency p x 0 = x (.inr (.inr i)) := by
    simp [frequency]
  funext i
  rcases i with i|(i|i)
  · rfl
  · rw [normalCoords,ha,hb];rfl
  · rw [normalCoords,ha,hb];rfl

theorem morse_phase (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p)
    (h₀ : ∀ i : Fin m, defect l T s i.succ = 0) :
    ∀ᶠ x in 𝓝 (0:V m),
      cyclicPhase l T (cuts s x) (heights x) (frequency p x) =
      Q (transform (scales l s p) x) + p * ((∑ i, l i) - ∑ i, T i) := by
  have ha : ∀ᶠ x in 𝓝 (0:V m), ∀ i, cuts s x i ∈ Set.Ioo (0:ℝ) (l i) := by
    apply eventually_all.mpr
    intro i
    exact (cuts_smooth s i).continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simpa only [cuts_zero] using hs i))
  have hb : ∀ᶠ x in 𝓝 (0:V m), ∀ i, 0 < frequency p x i := by
    apply eventually_all.mpr
    intro i
    exact (freq_smooth p i).continuous.continuousAt.eventually
      (lt_mem_nhds (by simpa only [frequency_zero] using hp))
  filter_upwards [ha,hb] with x ha hb
  rw [phase_exact ha hb,transform_eq_normal h₀]
  simp [frequency]

theorem morse_det {n : ℕ} [NeZero n] {D : Circuit n (m+1)} (hs : D.Cuts s) (hp : 0 < p) :
    |(fderiv ℝ (transform (scales (fun i => (D.legs i).length 0) s p)) 0).det| =
      √|(D.normalHessian s p).det| := by
  rw [transform_det (scales_smooth hs hp),D.normal_det hs hp,
    Real.sqrt_prod _ (fun i _ => (D.transverse_pos hs hp i).le)]
  rw [Finset.prod_congr (s₁ := univ) rfl (fun i _ => scales_zero hs p i),abs_of_nonneg
    (prod_nonneg (fun i _ => Real.sqrt_nonneg _))]
end Polygon.Transfer.NormalForm
