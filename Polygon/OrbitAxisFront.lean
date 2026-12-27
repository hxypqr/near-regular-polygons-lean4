import Polygon.OrbitAxisDensity

/-! # The outgoing planar factor and the marked radial factor

The identities apply at arbitrary longitudinal positions with positive
gaps. No equal-spacing or non-reflection hypothesis is required. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Hexagon.Packet

def outgoingFactor (ρ : ℝ) : ℂ := phase (-π/4) * ↑(√ρ / √(2*π))

def localFront (G : CornerPlan e T X) (u : Samples k) (ρ : ℝ) (η : Samples k)
    (i : Fin (k+1)) : ℂ :=
  if i ∈ G.cuts then ↑(η i / √(beforeGap e X u i * afterGap e X u i))
  else outgoingFactor ρ * ↑(η i / √(straightGap T u i))

theorem front_prod (G : CornerPlan e T X) (u : Samples k) (ρ : ℝ) (η : Samples k) :
    ∏ i, G.localFront u ρ η i =
    outgoingFactor ρ ^ G.cutsᶜ.card * ↑((∏ i, η i) * ∏ i, (√(G.gaps u i))⁻¹) := by
  have he (i : Fin (k+1)) : G.localFront u ρ η i =
      (if i ∈ G.cutsᶜ then outgoingFactor ρ else 1) * ↑(η i * (√(G.gaps u i))⁻¹) := by
    by_cases hi : i ∈ G.cuts <;> simp only [localFront,gaps,Finset.mem_compl,hi,div_eq_mul_inv,
      if_true,if_false,not_true_eq_false,not_false_eq_true,one_mul]
  simp_rw [he]
  rw [Finset.prod_mul_distrib,←Finset.prod_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,Finset.prod_const,← Complex.ofReal_prod,Finset.prod_mul_distrib]

theorem axis_count {r : ℕ} (hc : G.cuts.card = r) : G.cutsᶜ.card + r = k+1 := by
  subst r
  simpa only [Fintype.card_fin] using Finset.card_compl_add_card G.cuts

variable {r : ℕ} [NeZero r]

theorem Spaced.scale (hu : G.Spaced u) (hc : G.cuts.card = r)
    (hb : ∀ i, b i ^ 2 = 1) {ρ : ℝ} (hρ : 0 < ρ) :
    Longitudinal.base k * (√(Gram.matrix (G.graphForm b) ((u,fun _ => ρ),0)).det)⁻¹ *
      ρ^((r:ℝ)/2) * (√ρ / √(2*π))^G.cutsᶜ.card * (∏ i, (√(G.gaps u i))⁻¹) =
      (2*π)^((r:ℝ)/2-1) * (∏ i, (√(length hc i))⁻¹) := by
  have hd := axis_count hc
  rw [←hu.density hc hb hρ hd,←Axis.normalize hd,div_pow]
  ring

set_option maxHeartbeats 1000000 in
theorem Spaced.reduce (hu : G.Spaced u) (hc : G.cuts.card = r)
    (hb : ∀ i, b i ^ 2 = 1) (ρ : ℝ) (C : Cutoff) (η : Samples k) :
    Longitudinal.base k • (phase (((k:ℝ)+1)*π/4) *
      ((√(Gram.matrix (G.graphForm b) ((u,fun _ => ρ),0)).det)⁻¹ •
        ((C.chi r ρ:ℂ) * ∏ i, G.localFront u ρ η i))) =
      CircuitFamily.scalar r 1 *
        ↑(((∏ i, η i) * ∏ i, (√(length hc i))⁻¹) * C.band.weight ρ) := by
  by_cases hz : C.band.weight ρ = 0
  · simp [Cutoff.chi,hz]
  have hρ := C.band.positive_freq ρ hz
  have hs := congrArg Complex.ofReal (hu.scale hc hb hρ)
  simp only [Complex.ofReal_mul,Complex.ofReal_pow] at hs
  rw [front_prod,outgoingFactor,mul_pow,Cutoff.chi,CircuitFamily.scalar,mul_one,←Axis.outgoing
    (axis_count hc)]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  linear_combination (norm := ring) phase (((k:ℝ)+1)*π/4) * phase (-π/4)^G.cutsᶜ.card *
    ↑(∏ i, η i) * ↑(C.band.weight ρ) * hs

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
