import Polygon.OrbitWordParamConeCenter

/-! # Assembly of the local front phases into the cyclic physical trace integral -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

variable {n : ℕ} [NeZero n] (D : Circuit n (m+1))

def travelPhase (l T s : Arms m) (h p : ℝ) (x : V m) (i : Fin (m+1)) :=
  (frequency p x i/h) * (leftRadius l s x i + rightRadius s x i - T i)

/-- The Fourier coefficient of each localized front before extracting
the common frequency scale and phase. -/
def pulse (G : Gates m) (l T s : Arms m) (h p : ℝ) (x : V m)
    (i : Fin (m+1)) (e : Bool) :=
  ((1/h)/π) • (phase (travelPhase l T s h p x i) * samples D G l s h p x i e)

lemma sum_travel (l T s : Arms m) (h p : ℝ) (x : V m) :
    ∑ i, travelPhase l T s h p x i = cyclic l T s p x/h := by
  simp only [travelPhase,cyclic,cyclicPhase,Finset.sum_div,leftRadius,rightRadius,div_mul_eq_mul_div]

lemma phase_product {ι : Type} (I : Finset ι) (f : ι → ℝ) :
    ∏ i ∈ I, phase (f i) = phase (∑ i ∈ I, f i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [phase]
  | insert x s hx ih => rw [prod_insert hx,sum_insert hx,ih,phase_add]

lemma mix_complex (c : Fin (m+1) → ℂ) (u : Fin (m+1) → Bool → ℂ) :
    mix D (fun i e => c i * u i e) = (∏ i, c i) * mix D u := by
  simp only [mix,Complex.real_smul,prod_mul_distrib,mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma pulse_scale (h : ℝ) (u z : ℂ) :
    ((1/h)/π) • (z*u) = ((↑(2*π*h):ℂ)⁻¹ * z) * ((2:ℝ) • u) := by
  simp only [Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_mul,Complex.ofReal_one,
    Complex.ofReal_ofNat,div_eq_mul_inv,mul_inv_rev]
  ring

theorem pulse_eq (G : Gates m) (l T s : Arms m) (h p : ℝ) (x : V m) :
    mix D (pulse D G l T s h p x) =
      ((↑(2*π*h):ℂ)^(m+1))⁻¹ * (phase (cyclic l T s p x/h) * symbol D G l s h p x) := by
  unfold pulse symbol
  simp_rw [pulse_scale]
  rw [mix_complex,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,inv_pow,
    phase_product,sum_travel,mul_assoc]

/-- Spatial integration of the unscaled local kernels, with any
ancillary amplitude shared by the sheets. -/
def physical (G : Gates m) {l T s : Arms m} {p : ℝ} (H : Chart l T s p)
    (b : V m → ℂ) (h : ℝ) :=
  ∫ x in H.g '' H.U, b x * mix D (pulse D G l T s h p x)

theorem physical_eq (G : Gates m) {l T s : Arms m} {p : ℝ} (H : Chart l T s p)
    (b : V m → ℂ) (h : ℝ) :
    physical D G H b h = H.integral (fun x => b x * symbol D G l s h p x) h := by
  rw [physical,Chart.integral,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  rw [pulse_eq]
  ring

end Cone

end Polygon.Transfer.NormalForm
