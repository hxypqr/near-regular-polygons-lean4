import Polygon.OrbitWordParamConeInverse

/-! # Explicit finite heat combinations converging strongly to the wave -/

noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Recovery
open Real Filter Topology MeasureTheory Set Weierstrass

variable {f : ℝ → Ambient} {B δ : ℝ}

def time (k : ℕ) : ℝ := 1/(4*((k:ℝ)+1))

lemma time_pos (k : ℕ) : 0 < time k := by unfold time;positivity

def iterate (t : ℝ) (A : ℕ → Ambient) : ℕ → ℕ → Ambient
  | 0 => A
  | n+1 => fun k => (1 - radial t ^ 2) • iterate t A n k +
      (2*radial t) • iterate t A n (k+1) - iterate t A n (k+2)

def lifted (t : ℝ) (n k : ℕ) (s : ℝ) := radial s ^ k * bump t n s

lemma lifted_int (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) (t : ℝ) (n k : ℕ) :
    Integrable (fun s => lifted t n k s • f s) := by
  refine (weighted_int hc hb t n).norm.mono'
    ((((radial_cont.pow k).mul (bump_cont t n)).smul hc).aestronglyMeasurable)
    (ae_of_all _ fun s => ?_)
  change ‖lifted t n k s • f s‖ ≤ ‖bump t n s • f s‖
  rw [lifted,mul_smul,norm_smul,Real.norm_of_nonneg (pow_nonneg (radial_pos s).le k)]
  exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (radial_pos _).le (radial_le _))

def moments (H : ℝ → Ambient) (k : ℕ) : Ambient :=
  (2*(Z (time k):ℂ)) • H (time k)

lemma moments_eq {H : ℝ → Ambient}
    (hH : ∀ a, 0 < a → H a = ∫ t, coeff a t • f t) (t : ℝ) (k : ℕ) :
    moments H k = ∫ s, lifted t 0 k s • f s := by
  have hb : b (time k) = (k:ℝ)+1 := by unfold b time;field_simp
  have hz : (Z (time k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (sqrt_pos_of_pos (div_pos pi_pos (b_pos (time_pos k)))).ne'
  rw [moments,hH _ (time_pos k)]
  simp_rw [coeff_weight,hb]
  rw [integral_smul,smul_smul,show 2*(Z (time k):ℂ) * (1/2*(Z (time k):ℂ)⁻¹) = 1 by
     field_simp,one_smul]
  apply integral_congr_ae
  filter_upwards with s
  rw [lifted,bump,pow_zero,mul_one,radial,← pow_succ,← Real.exp_nat_mul,Nat.cast_succ,
    show -((k:ℝ)+1)*s^2 = ((k:ℝ)+1) * -(s^2) by ring]

lemma iterate_eq (hc : Continuous f) (hb : ∀ t, ‖f t‖ ≤ B) {H : ℝ → Ambient}
    (hH : ∀ a, 0 < a → H a = ∫ t, coeff a t • f t) (t : ℝ) (n k : ℕ) :
    iterate t (moments H) n k = ∫ s, lifted t n k s • f s := by
  induction n generalizing k with
  | zero => exact moments_eq hH t k
  | succ n ih =>
    have hi (k) := lifted_int hc hb t n k
    have h₁ : Integrable (fun s => (1-radial t^2) • (lifted t n k s • f s)) := (hi k).smul (1-radial t^2)
    have h₂ : Integrable (fun s => (2*radial t) • (lifted t n (k+1) s • f s)) := (hi (k+1)).smul (2*radial t)
    have h₃ : Integrable (fun s => (1-radial t^2) • (lifted t n k s • f s) +
        (2*radial t) • (lifted t n (k+1) s • f s)) := h₁.add h₂
    simp only [iterate,ih]
    rw [← integral_smul,← integral_smul,← integral_add h₁ h₂,
      ← integral_sub h₃ (hi _)]
    apply integral_congr_ae
    filter_upwards with s
    rw [smul_smul,smul_smul,← add_smul,← sub_smul]
    congr 1
    simp only [lifted,bump,pow_succ,peak]
    ring

def approximate (H : ℝ → Ambient) (t : ℝ) (n : ℕ) :=
  (mass t n)⁻¹ • iterate t (moments H) n 0

theorem strong_limit (hc : Continuous f) (he : ∀ t, f |t| = f t) (hb : ∀ t, ‖f t‖ ≤ B)
    {H : ℝ → Ambient} (hH : ∀ a, 0 < a → H a = ∫ s, coeff a s • f s) (t : ℝ) :
    Tendsto (approximate H t) atTop (𝓝 (f t)) := by
  refine (inverse hc he hb t).congr' (Eventually.of_forall fun n => ?_)
  simp only [approximate,iterate_eq hc hb hH,lifted,pow_zero,one_mul]

end Polygon.Hexagon.Packet.Spectral.Recovery
