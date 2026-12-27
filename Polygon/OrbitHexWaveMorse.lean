import Polygon.OrbitHexWaveJacobian
import Polygon.OrbitWordHessian

/-! Local change of variables for the actual cyclic phase, including
the volume factor at the critical point. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Quadratic
open Real Transfer OrbitMark Filter Topology
open scoped ContDiff

def cuts (s : Arms) (x : V) : Arms := ![s 0 + x 3,s 1 + x 4,s 2]

def heights (x : V) : Arms := ![x 0,x 1,x 2]

def frequency (p : ℝ) (x : V) : Arms := ![p+x 5,p+x 6,p]

def scales (l s : Arms) (p : ℝ) (i : Fin 3) (x : V) :=
  multiplier (l i) (cuts s x i) (frequency p x i) (frequency p x (i+1)) (heights x i)

variable {l s T : Arms} {p : ℝ}

lemma cuts_zero (s : Arms) : cuts s 0 = s := by
  ext i;fin_cases i <;> simp [cuts]

lemma heights_zero : heights 0 = 0 := by
  ext i;fin_cases i <;> rfl

lemma frequency_zero (p : ℝ) : frequency p 0 = fun _ => p := by
  ext i;fin_cases i <;> simp [frequency]

lemma scales_zero (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (p : ℝ) (i : Fin 3) :
    scales l s p i 0 = √(transverse (l i) (s i) p) := by
  rw [scales,cuts_zero,frequency_zero,heights_zero,Pi.zero_apply]
  exact multiplier_zero p (hs i)

lemma cuts_smooth (s : Arms) (i : Fin 3) : ContDiff ℝ ∞ (fun x => cuts s x i) := by
  fin_cases i <;> simp [cuts] <;> fun_prop

lemma freq_smooth (p : ℝ) (i : Fin 3) : ContDiff ℝ ∞ (fun x => frequency p x i) := by
  fin_cases i <;> simp [frequency] <;> fun_prop

lemma heights_smooth (i : Fin 3) : ContDiff ℝ ∞ (fun x => heights x i) := by
  fin_cases i <;> simp [heights] <;> fun_prop

lemma coeff_smooth {f g : V → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hp : 0 < f 0) : ContDiffAt ℝ ∞ (fun x => coeff (f x) (g x)) 0 := by
  have ha : 0 < f 0 ^ 2 + g 0 ^ 2 := by positivity
  exact ((((hf.pow 2).add (hg.pow 2)).contDiffAt.sqrt ha.ne').add hf.contDiffAt).inv
    (by dsimp;positivity)

lemma scales_smooth (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p) (i : Fin 3) :
    ContDiffAt ℝ ∞ (scales l s p i) 0 := by
  have ha := coeff_smooth (cuts_smooth s i) (heights_smooth i)
    (by rw [cuts_zero];exact (hs i).1)
  have hb := coeff_smooth (contDiff_const.sub (cuts_smooth s i)) (heights_smooth i)
    (show 0 < l i - cuts s 0 i by rw [cuts_zero];exact sub_pos.mpr (hs i).2)
  apply (contDiffAt_const.mul ((((freq_smooth p i).contDiffAt).mul ha).add
    (((freq_smooth p (i+1)).contDiffAt).mul hb))).sqrt
  rw [cuts_zero,heights_zero,frequency_zero]
  have ha' := coeff_pos (hs i).1 ((0:Arms) i)
  have hb' := coeff_pos (sub_pos.mpr (hs i).2) ((0:Arms) i)
  positivity

lemma transform_eq_normal (h₀ : defect l T s 0 = 0) (h₁ : defect l T s 1 = 0)
    (p : ℝ) (x : V) :
    transform (scales l s p) x =
      normalCoords l T (cuts s x) (heights x) (frequency p x) := by
  have ha : defect l T (cuts s x) 0 = x 3 := by
    norm_num [defect,cuts,show (0:Fin 3)-1 = 2 by decide] at h₀ ⊢
    change l 2 - s 2 + (s 0 + x 3) - T 0 = x 3
    linarith
  have hb : defect l T (cuts s x) 1 = x 4 - x 3 := by
    norm_num [defect,cuts] at h₁ ⊢
    linarith
  rw [normalCoords,ha,hb,transform]
  simp only [frequency,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val,
    add_sub_cancel_left]
  rfl

theorem morse_phase (hs : ∀ i, s i ∈ Set.Ioo (0:ℝ) (l i)) (hp : 0 < p)
    (h₀ : defect l T s 0 = 0) (h₁ : defect l T s 1 = 0) :
    ∀ᶠ x in 𝓝 (0:V),
      cyclicPhase l T (cuts s x) (heights x) (frequency p x) =
      Q (transform (scales l s p) x) + p * ((∑ i, l i) - ∑ i, T i) := by
  have ha : ∀ᶠ x in 𝓝 (0:V), ∀ i, cuts s x i ∈ Set.Ioo (0:ℝ) (l i) := by
    apply eventually_all.mpr
    intro i
    exact (cuts_smooth s i).continuous.continuousAt.eventually
      (isOpen_Ioo.mem_nhds (by simpa only [cuts_zero] using hs i))
  have hb : ∀ᶠ x in 𝓝 (0:V), ∀ i, 0 < frequency p x i := by
    apply eventually_all.mpr
    intro i
    exact (freq_smooth p i).continuous.continuousAt.eventually
      (lt_mem_nhds (by simpa only [frequency_zero] using hp))
  filter_upwards [ha,hb] with x ha hb
  rw [phase_exact ha hb,transform_eq_normal h₀ h₁]
  rfl

theorem morse_det {D : Circuit 6 3} (hs : D.Cuts s) (hp : 0 < p) :
    (fderiv ℝ (transform (scales (fun i => (D.legs i).length 0) s p)) 0).det =
      √|(D.normalHessian s p).det| := by
  rw [transform_det (scales_smooth hs hp),D.normal_det hs hp,
    Real.sqrt_prod _ (fun i _ => (D.transverse_pos hs hp i).le)]
  exact Finset.prod_congr rfl (fun i _ => scales_zero hs p i)

end Polygon.Hexagon.Packet.Quadratic
