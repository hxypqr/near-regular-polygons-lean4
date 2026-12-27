import Polygon.OrbitWordParamSchwartz

/-! # Two Fourier seminorms from finitely many integrable derivatives -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped SchwartzMap FourierTransform ContDiff

/-- Number of derivatives needed for the second absolute Fourier moment. -/
def order (m : ℕ) : ℕ := 2 + (volume : Measure (E m)).integrablePower

/-- The rescaling used for the Euclidean Fourier integral. -/
def scaled (a : 𝓢(E m, ℂ)) : 𝓢(E m, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ rescale a

def Sobolev (a : 𝓢(E m, ℂ)) (B : ℝ) : Prop :=
  ∀ j ≤ order m, (∫ y, ‖iteratedFDeriv ℝ j (⇑(scaled a)) y‖) ≤ B

lemma fourier_seminorm (a : 𝓢(E m, ℂ)) (d : ℕ) :
    SchwartzMap.seminorm ℝ d 0 (fourierNormal a) ≤
      2^d * ∑ j ∈ range (d+1), ∫ y, ‖iteratedFDeriv ℝ j (⇑(scaled a)) y‖ := by
  apply SchwartzMap.seminorm_le_bound ℝ _ _ _
    (mul_nonneg (by positivity) (sum_nonneg (fun _ _ => integral_nonneg fun _ => norm_nonneg _)))
  intro y
  have he := Real.pow_mul_norm_iteratedFDeriv_fourier_le ((scaled a).smooth ⊤)
    (fun k j _ _ => (scaled a).integrable_pow_mul_iteratedFDeriv volume k j)
    (k:=0) (n:=d) (K:=⊤) le_top le_top y
  change ‖y‖ ^ d * ‖iteratedFDeriv ℝ 0 (𝓕 (⇑(scaled a))) y‖ ≤ _
  simpa only [pow_zero,one_mul,Nat.cast_zero,mul_zero,zero_add,sum_product,range_one,
    sum_singleton] using he

lemma Sobolev.seminorm {a : 𝓢(E m, ℂ)} {B : ℝ} (hb : Sobolev a B)
    {d : ℕ} (hd : d ≤ order m) :
    SchwartzMap.seminorm ℝ d 0 (fourierNormal a) ≤ 2^d * ((d+1:ℕ) * B) := by
  refine (fourier_seminorm a d).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  calc
    _ ≤ ∑ _ ∈ range (d+1), B := sum_le_sum (fun i hi => hb i (by
      rw [mem_range] at hi
      omega))
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]

def fourierBound (m : ℕ) (B : ℝ) :=
  let p := (volume : Measure (E m)).integrablePower
  2 ^ p * (∫ x : E m, (1 + ‖x‖) ^ (-(p:ℝ))) *
    (B + 2^(order m) * ((order m+1:ℕ) * B))

lemma fourierBound_nonneg {B : ℝ} (hb : 0 ≤ B) : 0 ≤ fourierBound m B := by
  unfold fourierBound
  dsimp only
  positivity

theorem Sobolev.major_le {a : 𝓢(E m, ℂ)} {B : ℝ} (hb : Sobolev a B) :
    major (fourierNormal a) ≤ fourierBound m B := by
  have hz : SchwartzMap.seminorm ℝ 0 0 (fourierNormal a) ≤ B := by
    simpa only [Nat.zero_add,Nat.cast_one,one_mul,pow_zero] using hb.seminorm (Nat.zero_le _)
  unfold major fourierBound
  dsimp only
  exact mul_le_mul_of_nonneg_left (add_le_add hz (hb.seminorm le_rfl)) (by positivity)

end Polygon.Transfer.NormalForm
