import Polygon.OrbitWordCircuit

/-! # Transverse stationary-phase factors

One leg contributes a radial amplitude and the inverse square root of
its positive transverse Hessian. Their product is independent of the
cut position. The frequency power removed this way is exactly the
one included in the model band.
-/
noncomputable section
namespace Polygon
namespace Transfer
open Real Filter Topology Module Finset MeasureTheory

def transverse (ℓ s ρ : ℝ) := ρ * ℓ / (s * (ℓ-s))

lemma radial_cancel {ℓ s ρ : ℝ} (hℓ : 0 < ℓ) (hs : 0 < s) (he : s < ℓ)
    (hρ : 0 < ρ) (A : ℝ) :
    A / √(s*(ℓ-s)) / √(transverse ℓ s ρ) = (A / √ℓ) / √ρ := by
  have hp := sub_pos.mpr he
  rw [transverse,sqrt_div (mul_nonneg hρ.le hℓ.le),sqrt_mul hρ.le]
  have h₁ : 0 < √(s*(ℓ-s)) := by positivity
  have h₂ : 0 < √ℓ := by positivity
  have h₃ : 0 < √ρ := by positivity
  field_simp

lemma half_power {ρ : ℝ} (hρ : 0 < ρ) (r : ℕ) : (√ρ) ^ r = ρ ^ ((r:ℝ)/2) := by
  rw [sqrt_eq_rpow,← Real.rpow_mul_natCast hρ.le]
  congr 1
  ring

namespace Circuit

variable {n r : ℕ} [NeZero n] [NeZero r] (C : Circuit n r)

def Cuts (s : Fin r → ℝ) : Prop :=
  ∀ i, s i ∈ Set.Ioo (0:ℝ) ((C.legs i).length 0)

def density (s : Fin r → ℝ) (η : Fin r → Bool) (ρ : ℝ) :=
  (-1:ℝ)^(C.hits + ∑ i, (η i).toNat) *
    ∏ i, cone n (C.angle i (η i)) / √(s i * ((C.legs i).length 0 - s i)) /
      √(transverse ((C.legs i).length 0) (s i) ρ)

theorem principal_weight (b : Cutoff) {s : Fin r → ℝ} (hs : C.Cuts s)
    (η : Fin r → Bool) (ρ : ℝ) :
    b.chi r ρ * C.density s η ρ = C.lift η * b.band.weight ρ := by
  by_cases hw : b.band.weight ρ = 0
  · simp [Cutoff.chi,hw]
  have hp := b.band.positive_freq ρ hw
  unfold density
  simp_rw [fun i => radial_cancel (C.length_pos i) (hs i).1 (hs i).2 hp]
  rw [prod_div_distrib,prod_const,card_univ,Fintype.card_fin,half_power hp,lift,Cutoff.chi]
  have hq := (Real.rpow_pos_of_pos hp ((r:ℝ)/2)).ne'
  field_simp

def stationary (b : Cutoff) (d : ℕ) (s : Fin r → ℝ) (v : ℝ) :=
  ∑ η : Fin r → Bool, ∫ ρ, b.chi r ρ * C.density s η ρ * cos (ρ*v - (d:ℝ)*(π/2))

theorem stationary_eq (b : Cutoff) (d : ℕ) {s : Fin r → ℝ}
    (hs : C.Cuts s) (v : ℝ) :
    C.stationary b d s v = C.W * b.band.profile d 0 v := by
  rw [stationary,← C.sheet_sum,sum_mul]
  apply sum_congr rfl
  intro η _
  rw [Wave.Band.profile,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with ρ
  rw [C.principal_weight b hs η ρ,Wave.Band.kernel]
  simp only [pow_zero,mul_one,Nat.cast_zero,zero_mul,add_zero,mul_assoc]

end Circuit
end Transfer
end Polygon
