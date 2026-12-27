import Polygon.OrbitWordParamConeSlotLeg
import Polygon.OrbitWordParamConeProductError

/-! # Uniform error in the finite product of signed direct expansions -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}


variable {ι : Type} [Fintype ι]

lemma common_scale (d : ι → ℝ) (hd : ∀ i, 0 < d i) :
    ∃ a : ℝ, 0 < a ∧ ∀ i, a ≤ d i := by
  have hs : ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ i, a ≤ d i := eventually_all.mpr
    (fun i => ((eventually_lt_nhds (hd i)).filter_mono nhdsWithin_le_nhds).mono
      (fun _ he => he.le))
  obtain ⟨a,ha,he⟩ := (hs.and self_mem_nhdsWithin).exists
  exact ⟨a,he,ha⟩

lemma scaled_product (A B R : ι → ℝ) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (hr : ∀ i, 0 ≤ R i) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h ∈ Ioc (0:ℝ) 1, ∀ f g : ι → ℂ,
      (∀ i, ‖f i‖ ≤ A i/h) → (∀ i, ‖g i‖ ≤ B i/h) →
      (∀ i, ‖f i - g i‖ ≤ R i*h^(k+Fintype.card ι)) →
      ‖∏ i, f i - ∏ i, g i‖ ≤ C*h^k := by
  obtain ⟨C,hC,hc⟩ := product_error Finset.univ (fun i => A i + B i) R
    (fun i => add_nonneg (ha i) (hb i)) hr
  refine ⟨C,hC,fun h hh f g hf hg he => ?_⟩
  have hpos := hh.1
  have hs (u : ℂ) : ‖(h:ℂ)*u‖ = ‖u‖*h := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hpos,mul_comm]
  have hw := hc (h^(k+Fintype.card ι))⁻¹ (by positivity)
    (fun i => (h:ℂ) * f i) (fun i => (h:ℂ) * g i)
    (fun i => (hs _).trans_le (((le_div_iff₀ hpos).mp (hf i)).trans
      (le_add_of_nonneg_right (hb i))))
    (fun i => (hs _).trans_le (((le_div_iff₀ hpos).mp (hg i)).trans
      (le_add_of_nonneg_left (ha i))))
    (fun i => by
      rw [←mul_sub,hs,inv_mul_le_iff₀ (by positivity : 0 < h^(k+Fintype.card ι)),mul_comm _ (R i)]
      exact (mul_le_of_le_one_right (norm_nonneg _) hh.2).trans (he i))
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,←mul_sub,
    Finset.prod_const,Finset.card_univ,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hpos,inv_mul_le_iff₀ (by positivity : 0 < h^(k+Fintype.card ι)),pow_add] at hw
  rw [mul_comm (h^k),mul_assoc,mul_comm (h^k)] at hw
  exact (mul_le_mul_iff_right₀ (by positivity : 0 < h^Fintype.card ι)).mp hw

variable [DecidableEq ι]

def choices (L : ι → Beam N) := Fintype.piFinset (fun i => (L i).images)

def paths (L : ι → Beam N) (W : ι → Slab) (z : space N) (X Y : ι → Plane)
    (h : ℝ) (P T : ι → ℝ) :=
  ∑ l ∈ choices L, ∏ i, sign (l i) * (L i).pulse (l i) (W i) z (X i) (Y i) h (P i) (T i)

lemma paths_eq (L : ι → Beam N) (W : ι → Slab) (z : space N) (X Y : ι → Plane)
    (h : ℝ) (P T : ι → ℝ) :
    paths L W z X Y h P T = ∏ i, (L i).model (W i) z (X i) (Y i) h (P i) (T i) :=
  (Finset.prod_univ_sum (κ:=fun _ => Image) (fun i => (L i).images)
    (fun i l => sign l * (L i).pulse l (W i) z (X i) (Y i) h (P i) (T i))).symm

end Beam

end Polygon.Transfer.NormalForm.Sectors
