import Polygon.OrbitWordParamSteps

/-! # Accumulation of short-time errors tested on a single spectral mode -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open Tail Hexagon.Packet.Spectral
open scoped InnerProductSpace

namespace LocalStep

variable {K : Body}
local notation "flow" => Hexagon.Packet.Spectral.U

def modeCost (A : LocalStep K) (j : ℕ) (a : Step) :=
  ‖flow K a.dt (basis K j) - recombine A a (basis K j)‖

def modeTotal (A : LocalStep K) (j : ℕ) (l : List Step) := (l.map (modeCost A j)).sum

def amplification (A : LocalStep K) (l : List Step) :=
  (l.map fun a => max 1 ‖recombine A a‖).prod

lemma mode_nonneg (A : LocalStep K) (j : ℕ) (l : List Step) : 0 ≤ modeTotal A j l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    exact add_nonneg (norm_nonneg (flow K a.dt (basis K j) - recombine A a (basis K j))) ih

lemma amplification_ge (A : LocalStep K) (l : List Step) : 1 ≤ amplification A l := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih => exact one_le_mul_of_one_le_of_one_le (le_max_left _ _) ih

lemma mode_cost_le (A : LocalStep K) (j : ℕ) (a : Step) :
    modeCost A j a ≤ ∑ i, ‖exactStep K a i (basis K j) - A a i (basis K j)‖ := by
  rw [modeCost,← recombine_exact K a,recombine,recombine,
    _root_.sum_apply,_root_.sum_apply,← sum_sub_distrib]
  exact norm_sum_le univ (fun i => exactStep K a i (basis K j) - A a i (basis K j))

theorem mode_stability (A : LocalStep K) (j : ℕ) (l : List Step) :
    ‖flow K (time l) (basis K j) - product A l (basis K j)‖ ≤
      amplification A l * modeTotal A j l := by
  induction l with
  | nil =>
    change ‖flow K 0 (basis K j) - basis K j‖ ≤ 1*0
    rw [Hexagon.Packet.Spectral.initial]
    change ‖basis K j - basis K j‖ ≤ _
    rw [sub_self,mul_zero]
    exact (_root_.norm_zero (E:=Mass K)).le
  | cons a l ih =>
    let u := flow K (time l) (basis K j)
    let v := product A l (basis K j)
    let B := recombine A a
    let c := max 1 ‖B‖
    have hc : 1 ≤ c := le_max_left _ _
    have hA := amplification_ge A l
    have hb : ‖B‖ ≤ c := le_max_right _ _
    change ‖flow K (a.dt + time l) (basis K j) - B v‖ ≤
      (c * amplification A l) * (modeCost A j a + modeTotal A j l)
    rw [← Hexagon.Packet.Spectral.group,mul_add]
    change ‖flow K a.dt u - B v‖ ≤ _
    refine (norm_sub_le_norm_sub_add_norm_sub _ (B u) _).trans (add_le_add ?_ ?_)
    · have he : ‖flow K a.dt u - B u‖ = modeCost A j a := by
        unfold u
        rw [U_basis,map_smul,map_smul,← smul_sub,norm_smul,frequency,norm_phase,one_mul]
        rfl
      rw [he]
      exact le_mul_of_one_le_left (by unfold modeCost; positivity)
        (one_le_mul_of_one_le_of_one_le hc hA)
    · rw [← map_sub,mul_assoc]
      exact (B.le_opNorm (u-v)).trans
        (mul_le_mul hb ih (norm_nonneg (u-v)) (zero_le_one.trans hc))

end LocalStep

variable {K : Body} {C : Cutoff} {h B σ M : ℝ}

theorem bandTrace_mode (hh : 0 < h) (hσ : 0 < σ) (hs : σ ≤ spectralSlope K)
    (hb : ∀ t, C.band.weight t ≠ 0 → t ≤ B) (A : Operators (Mass K)) (hM : 0 ≤ M)
    (hu : ∀ j, C.band.weight (h * speed K j) ≠ 0 → ‖A (basis K j)‖ ≤ M) :
    ‖bandTrace K C h A‖ ≤ B^2/(σ*h^2) * (M * (chiBound C).choose) := by
  let N := ⌊B^2/(σ*h^2)⌋₊
  have hf (j : ℕ) :
      ‖⟪basis K j,A (band K C h (basis K j))⟫_ℂ‖ ≤ M * (chiBound C).choose := by
    refine (norm_inner_le_norm (𝕜:=ℂ) (basis K j) (A (band K C h (basis K j)))).trans ?_
    rw [(basis K).orthonormal.norm_eq_one,one_mul,band_basis,map_smul,norm_smul,mul_comm]
    by_cases hz : C.band.weight (h * speed K j) = 0
    · simp only [bandCoeff,Cutoff.chi,hz,zero_mul,Complex.ofReal_zero,norm_zero,mul_zero]
      exact mul_nonneg hM (chiBound C).choose_spec.1
    exact mul_le_mul (hu j hz) (bandBound K C h j) (norm_nonneg _) hM
  rw [bandTrace_fin _ _ N (high_mode hh hσ hs hb)]
  refine (norm_sum_le _ _).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [sum_const,card_range,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity))
    (mul_nonneg hM (chiBound C).choose_spec.1)

end Polygon.Transfer.NormalForm
