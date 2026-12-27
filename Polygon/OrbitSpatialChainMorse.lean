import Polygon.OrbitSpatialChainJacobian

/-! # Exact transverse Morse coordinates for a straight developed leg

Each interval can have its own positive frequency. At common frequency
the Jacobian cancels the inverse square-root densities of the subdivided
intervals. This computation precedes integration in the longitudinal
and frequency variables. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Chain
open Finset Real Filter Topology
open scoped ContDiff
variable {k : ℕ}


def resistance (g p : Edges k) (z : Heights k) (i : Fin (k+1)) :=
  (√((g i)^2 + (jump z i)^2) + g i) / (2 * p i)

def morse (g p : Edges k) := changeHeight (resistance g p)

def travel (g p : Edges k) (z : Heights k) :=
  ∑ i, p i * √((g i)^2 + (jump z i)^2)

variable {g p : Edges k} (hg : ∀ i, 0 < g i) (hp : ∀ i, 0 < p i)

lemma jump_zero (i : Fin (k+1)) : jump (0:Heights k) i = 0 := by
  cases i using Fin.cases <;> simp [jump,pad_zero]

lemma jump_smooth (i : Fin (k+1)) : ContDiff ℝ ∞ (fun z : Heights k => jump z i) := by
  cases i using Fin.cases with
  | zero => simpa only [jump,Fin.cons_zero] using (pad_smooth (0:Fin (k+1)))
  | succ i =>
    simp only [jump,Fin.cons_succ]
    exact (pad_smooth i.succ).sub (by fun_prop)

include hg hp in
lemma resistance_pos (z : Heights k) (i : Fin (k+1)) : 0 < resistance g p z i :=
  div_pos (add_pos_of_nonneg_of_pos (sqrt_nonneg _) (hg i)) (by have := hp i; positivity)

include hg in
lemma resistance_smooth (p : Edges k) (i : Fin (k+1)) :
    ContDiffAt ℝ ∞ (fun z => resistance g p z i) 0 := by
  have ha := hg i
  exact ((((contDiffAt_const.add ((jump_smooth i).pow 2).contDiffAt).sqrt
    (by dsimp; positivity)).add contDiffAt_const).div_const _)

include hg in
lemma resistance_zero (p : Edges k) (i : Fin (k+1)) : resistance g p 0 i = g i / p i := by
  rw [resistance,jump_zero,zero_pow (by decide : 2 ≠ 0),add_zero,sqrt_sq (hg i).le,
    ← two_mul,mul_div_mul_left _ _ (two_ne_zero : (2:ℝ) ≠ 0)]

include hg hp in
theorem morse_smooth : ContDiffAt ℝ ∞ (morse g p) 0 :=
  change_smooth (resistance_smooth hg p) (resistance_pos hg hp 0)

lemma morse_zero (g p : Edges k) : morse g p 0 = 0 := by
  ext i
  simp [morse,changeHeight,rotate,pad_zero]

include hg hp in
theorem phase_exact (z : Heights k) :
    travel g p z = (∑ i, p i*g i) + (∑ i, morse g p z i ^ 2)/2 := by
  unfold travel morse changeHeight
  rw [energy (resistance_pos hg hp z) z,Finset.sum_div,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have ha := hg i
  have hb := hp i
  have he := Real.sq_sqrt (show 0 ≤ g i ^ 2 + jump z i ^ 2 by positivity)
  rw [resistance]
  field_simp
  nlinarith only [he]

include hg hp in
theorem morse_det :
    (fderiv ℝ (morse g p) 0).det = √((∑ i, g i/p i)/(∏ i, g i/p i)) := by
  rw [morse,jacobian (resistance_smooth hg p) (resistance_pos hg hp 0)]
  simp_rw [resistance_zero hg]

include hg in
theorem common_det {ρ : ℝ} (hρ : 0 < ρ) :
    (fderiv ℝ (morse g (fun _ => ρ)) 0).det = √(ρ^k * (∑ i, g i)/(∏ i, g i)) := by
  rw [morse_det hg (fun _ => hρ),← Finset.sum_div,prod_div_distrib,prod_const,
    card_univ,Fintype.card_fin,pow_succ]
  congr 1
  have h := prod_pos (s:=univ) (fun i _ => hg i)
  field_simp

include hg in
theorem cancel_density {ρ : ℝ} (hρ : 0 < ρ) :
    (∏ i, (√(g i))⁻¹) / (fderiv ℝ (morse g (fun _ => ρ)) 0).det =
      (√(ρ^k * ∑ i, g i))⁻¹ := by
  have h := prod_pos (s:=univ) (fun i _ => hg i)
  have hs := sum_pos (s:=univ) (fun i _ => hg i) univ_nonempty
  rw [common_det hg hρ,Real.sqrt_div (by positivity),prod_inv_distrib,
    ← Real.sqrt_prod _ (fun i _ => (hg i).le)]
  field_simp

end Polygon.Transfer.NormalForm.Sectors.Chain
