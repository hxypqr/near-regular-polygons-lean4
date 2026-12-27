import Polygon.WaveRates
import Polygon.WaveRescale

/-! Taylor jets on the polygon parameter space and restriction to a line. -/
noncomputable section
namespace Polygon.Wave
open Module Filter Finset
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {j : ℕ}

/-- Coefficient of order `j` in the Taylor expansion along the indicated line. -/
def part (F : E → ℝ) (j : ℕ) (x : E) :=
  iteratedFDeriv ℝ j F 0 (fun _ => x) / j.factorial

def line (x : E) := (ContinuousLinearMap.id ℝ ℝ).smulRight x

lemma line_apply (x : E) (t : ℝ) : line x t = t • x := rfl

lemma smooth_line {F : E → ℝ} (h : ContDiffAt ℝ (j : ℕ) F 0) (x : E) :
    ContDiffAt ℝ (j : ℕ) (F ∘ line x) 0 :=
  ContDiffAt.comp _ (by simpa using h : ContDiffAt ℝ (j:ℕ) F (line x 0))
    (line x).contDiff.contDiffAt

lemma coeff_line {F : E → ℝ} (h : ContDiffAt ℝ (j : ℕ) F 0) (x : E) :
    coeff (F ∘ line x) j = part F j x := by
  obtain ⟨s,hs,hF⟩ := h.contDiffOn le_rfl (by simp)
  obtain ⟨t,ht,ho,h₀⟩ := mem_nhds_iff.mp hs
  have hu : UniqueDiffOn ℝ (line x ⁻¹' t) := (ho.preimage (line x).continuous).uniqueDiffOn
  have hx : line x 0 ∈ t := by simpa using h₀
  have hlin := (line x).iteratedFDerivWithin_comp_right (hF.mono ht) ho.uniqueDiffOn hu hx
    (i := j) le_rfl
  rw [iteratedFDerivWithin_eq_iteratedFDeriv hu (smooth_line h x) hx,
    iteratedFDerivWithin_eq_iteratedFDeriv ho.uniqueDiffOn (by simpa using h) hx] at hlin
  rw [coeff, iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
    (smooth_line h x) (Set.left_mem_Icc.mpr zero_le_one), iteratedDeriv_eq_iteratedFDeriv, hlin,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [part, line_apply]

lemma coeff_difference {B F : E → ℝ} (hB : ContDiffAt ℝ (j : ℕ) B 0)
    (hF : ContDiffAt ℝ (j : ℕ) F 0) (x : E) :
    coeff (B ∘ line x - F ∘ line x) j = part B j x - part F j x := by
  rw [← coeff_line hB, ← coeff_line hF, coeff, coeff, coeff,
    iteratedDerivWithin_sub (Set.left_mem_Icc.mpr zero_le_one) (uniqueDiffOn_Icc zero_lt_one)
      (smooth_line hB x).contDiffWithinAt (smooth_line hF x).contDiffWithinAt,
    sub_div]

lemma part_smul (F : E → ℝ) (j : ℕ) (r : ℝ) (x : E) :
    part F j (r • x) = r^j * part F j x := by
  let M := iteratedFDeriv ℝ j F 0
  have he : M (fun _ => r • x) = r^j * M (fun _ => x) := by
    simpa using M.map_smul_univ (fun _ => r) (fun _ => x)
  rw [part, he, part, mul_div_assoc]

variable [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
lemma diagonal_split (M : E [×(j+1)]→L[ℝ] ℝ)
    (b : Basis (Fin (finrank ℝ E)) ℝ E) :
    (fun x => M (fun _ => x)) =
      fun x => ∑ i, b.coord i x * (M.curryLeft (b i) (fun _ => x)) := by
    funext x
    have hc : M.curryLeft x = ∑ i, b.coord i x • M.curryLeft (b i) := by
      have e := congrArg M.curryLeft (b.sum_repr x)
      simp only [map_sum, map_smul] at e
      exact e.symm
    have ht := congrArg (fun m : E [×j]→L[ℝ] ℝ => m (fun _ => x)) hc
    simp only [_root_.sum_apply, _root_.smul_apply,
      smul_eq_mul] at ht
    rw [← ht, ContinuousMultilinearMap.curryLeft_apply]
    exact congrArg M (by funext i; cases i using Fin.cases <;> simp)

lemma diagonal_degree (M : E [×j]→L[ℝ] ℝ) :
    Grid.Degree j (fun x => M (fun _ => x)) := by
  induction j with
  | zero =>
    have he : (fun x => M (fun _ => x)) = fun _ : E => M 0 := by
      funext x
      exact congrArg M (Subsingleton.elim _ _)
    rw [he]
    exact .const _ _
  | succ j ih =>
    let b := Module.finBasis ℝ E
    have he := diagonal_split M b
    rw [he]
    exact degree_sum univ _ (fun i => .mul (b.coord i) (ih _))

theorem part_degree (F : E → ℝ) (j : ℕ) : Grid.Degree j (part F j) := by
  have he : part F j = fun x =>
      (j.factorial:ℝ)⁻¹ * iteratedFDeriv ℝ j F 0 (fun _ => x) := by
    funext x
    rw [part, div_eq_inv_mul]
  rw [he]
  exact .scale _ (diagonal_degree _)

theorem kill_diagonal (Λ : Dual ℝ (E → ℝ)) (h : ∀ ξ, symbol Λ j ξ = 0)
    (M : E [×j]→L[ℝ] ℝ) : Λ (fun x => M (fun _ => x)) = 0 := by
  induction j generalizing Λ with
  | zero =>
    have he : (fun x => M (fun _ => x)) = M 0 • power 0 (0 : Dual ℝ E) := by
      funext x
      simp only [Pi.smul_apply, power, pow_zero, smul_eq_mul, mul_one]
      exact congrArg M (Subsingleton.elim _ _)
    rw [he, map_smul, show Λ (power 0 (0 : Dual ℝ E)) = 0 from h 0, smul_zero]
  | succ j ih =>
    let b := Module.finBasis ℝ E
    have he : (fun x => M (fun _ => x)) =
        ∑ i, (fun x => b.coord i x * M.curryLeft (b i) (fun _ => x)) := by
      rw [diagonal_split M b]
      funext x
      rw [Finset.sum_apply]
    rw [he,map_sum]
    apply sum_eq_zero
    intro i _
    exact ih (twist Λ (b.coord i)) (polarize h (b.coord i)) (M.curryLeft (b i))

theorem kill_part (Λ : Dual ℝ (E → ℝ)) (h : ∀ ξ, symbol Λ j ξ = 0)
    (F : E → ℝ) : Λ (part F j) = 0 := by
  have he : part F j = (j.factorial:ℝ)⁻¹ •
      (fun x => iteratedFDeriv ℝ j F 0 (fun _ => x)) := by
    funext x
    rw [part, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  rw [he, map_smul, kill_diagonal Λ h, smul_zero]

end Polygon.Wave

