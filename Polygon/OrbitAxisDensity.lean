import Polygon.OrbitAxisEliminate
import Polygon.OrbitMobileFrozen

/-! # Radial density of the stationary axis

Every smooth leg carries the outgoing planar factor. Each marked leg
carries a radial inverse square root. The Gram determinant cancels
every artificial subdivision length and the spectral cutoff cancels
all remaining powers of the common frequency.
-/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Filter Topology Longitudinal CutOrder
open scoped Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}

open Hexagon.Packet

variable {r : ℕ} [NeZero r]

theorem Spaced.axis_length_pos (hu : G.Spaced u) (hc : G.cuts.card = r) (i : Fin r) :
    0 < length hc i := by
  obtain ⟨A⟩ := hu.prefix ⟨_,marked hc 0⟩
  rw [← A.leg hc i]
  exact add_pos (A.pos _) ((hu _).1 (marked hc _)).1

namespace Axis
variable {d : ℕ}

lemma power_half (r : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ρ^((r:ℝ)/2) = (√ρ)^r := by
  rw [Real.sqrt_eq_rpow,←Real.rpow_mul_natCast hρ.le]
  congr 1
  ring

omit [NeZero r] in
lemma normalize (hd : d + r = k+1) :
    Longitudinal.base k / (√(2*π))^d = (2*π)^((r:ℝ)/2-1) := by
  have hh : (d:ℝ)+r = (k:ℝ)+1 := by exact_mod_cast hd
  have hp : 0 < 2*π := by positivity
  rw [Longitudinal.base,← power_half _ hp,← Real.rpow_sub hp]
  congr 1
  linarith

omit [NeZero r] in
lemma outgoing (hd : d + r = k+1) :
    phase (((k:ℝ)+1)*π/4) * phase (-π/4)^d = phase ((r:ℝ)*π/4) := by
  have hh : (d:ℝ)+r = (k:ℝ)+1 := by exact_mod_cast hd
  have he (m : ℕ) : phase (-π/4)^m = phase ((m:ℝ)*(-π/4)) := by
    induction m with
    | zero => simp [phase]
    | succ m ih => rw [pow_succ,ih,←phase_add,Nat.cast_succ,add_mul,one_mul]
  rw [he,←phase_add,←hh]
  congr 1
  ring

end Axis

theorem Spaced.density (hu : G.Spaced u) (hc : G.cuts.card = r)
    (hb : ∀ i, b i ^ 2 = 1) {ρ : ℝ} (hρ : 0 < ρ) {d : ℕ} (hd : d + r = k+1) :
    (√(Gram.matrix (G.graphForm b) ((u,fun _ => ρ),0)).det)⁻¹ *
       (ρ^((r:ℝ)/2) * (√ρ)^d * ∏ i, (√(G.gaps u i))⁻¹) =
       ∏ i, (√(length hc i))⁻¹ := by
  have hp := Finset.prod_pos (s:=Finset.univ) (fun i _ => hu.gaps_pos i)
  have hl := Finset.prod_pos (s:=Finset.univ) (fun i _ => hu.axis_length_pos hc i)
  have hpow : √(ρ^(k+1)) = (√ρ)^(k+1) := by
    rw [← Axis.power_half _ hρ,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul hρ.le]
    congr 1
    ring
  rw [hu.gram_det hc hb ρ,Real.sqrt_mul (by positivity),Real.sqrt_div hl.le,
    hpow,Axis.power_half _ hρ,mul_comm ((√ρ)^r),←pow_add,hd,
    Finset.prod_inv_distrib,Finset.prod_inv_distrib,
    ←Real.sqrt_prod _ (fun i _ => (hu.gaps_pos i).le),
    ←Real.sqrt_prod _ (fun i _ => (hu.axis_length_pos hc i).le)]
  field_simp

end Polygon.Transfer.NormalForm.Sectors.CornerPlan
