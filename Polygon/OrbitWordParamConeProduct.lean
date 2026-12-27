import Polygon.OrbitWordParamConeUniform
import Polygon.OrbitWordParamJetWindows
import Polygon.OrbitHexWaveConePrincipal

/-! # Uniform products of the cone jumps and signed sheet sums -/

noncomputable section
namespace Polygon.Transfer.NormalForm
open Real Filter Topology MeasureTheory Finset Hexagon.Packet OrbitMark

variable {m : ℕ}

open scoped ContDiff
namespace Cone
open Hexagon.Packet.Front

lemma product_bound {ι : Type} (s : Finset ι) (f : ι → ℂ) (M : ι → ℝ) (hm : ∀ i, 0 ≤ M i) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Set.Icc (0:ℝ) 1, ∀ g : ι → ℂ,
      (∀ i, ‖g i - f i‖ ≤ M i * h) → ‖∏ i ∈ s, g i - ∏ i ∈ s, f i‖ ≤ B*h := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,le_rfl,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨B,hB,he⟩ := ih
    have hM := hm i
    refine ⟨(M i + ‖f i‖)*B + M i * ‖∏ j ∈ s, f j‖,by positivity,fun h hh g hg => ?_⟩
    have ha : ‖g i‖ ≤ M i + ‖f i‖ :=
      (norm_le_norm_sub_add _ (f i)).trans
        (add_le_add ((hg i).trans (mul_le_of_le_one_right hM hh.2)) le_rfl)
    rw [prod_insert hi,prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (g i * ∏ j ∈ s, f j) _).trans ?_
    rw [← mul_sub,← sub_mul,norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul ha (he h hh g hg) (norm_nonneg _) (by positivity))
      (mul_le_mul_of_nonneg_right (hg i) (norm_nonneg _))).trans (le_of_eq (by ring))

variable {n : ℕ} [NeZero n] (D : Circuit n (m+1)) {a b ε : ℝ}

abbrev Gates (m : ℕ) := Fin (m+1) → Bool → Gate

def mix (u : Fin (m+1) → Bool → ℂ) : ℂ :=
  ∑ η : Fin (m+1) → Bool, ((-1:ℝ)^(D.hits + ∑ i, (η i).toNat)) •
    ∏ i, u i (η i)

def face (i : Fin (m+1)) (e : Bool) := (cone n (D.angle i e) : ℂ)

theorem mix_face : mix D (face D) = ↑(angular D) := by
  simp only [mix,face,angular,Complex.ofReal_sum,Complex.ofReal_mul,
    Complex.ofReal_prod,Complex.real_smul]

theorem mixture (M : Fin (m+1) → Bool → ℝ) (hm : ∀ i e, 0 ≤ M i e) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ h ∈ Set.Icc (0:ℝ) 1, ∀ u : Fin (m+1) → Bool → ℂ,
      (∀ i e, ‖u i e - face D i e‖ ≤ M i e * h) → ‖mix D u - ↑(angular D)‖ ≤ B*h := by
  choose B hB he using fun η : Fin (m+1) → Bool =>
    product_bound Finset.univ (fun i => face D i (η i)) (fun i => M i (η i)) (fun i => hm _ _)
  refine ⟨∑ η, B η,Finset.sum_nonneg (fun i _ => hB i),fun h hh u hu => ?_⟩
  rw [← mix_face,mix,mix,← sum_sub_distrib,sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun η _ => ?_)
  rw [← smul_sub,norm_smul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
  exact he η h hh _ (fun i => hu i (η i))

def responses (G : Gates m) (r s : Arms m) (h p : ℝ) (i : Fin (m+1)) (e : Bool) :=
  (G i e).normal n (D.angle i e) (r i) (s i) h p

/-- A single choice of gates works for all radii, all positive frequencies
above the threshold and all sufficiently small parameters. -/
theorem choose_gates (hn : 5 ≤ n) (ha : 0 < a) (hb : 0 < b) (hε : 0 < ε) :
    ∃ (G : Gates m) (M : ℝ), 0 ≤ M ∧ ∀ r s : Arms m,
      (∀ i, r i ∈ Set.Icc a b) → (∀ i, s i ∈ Set.Icc a b) →
      ∀ h p, 0 < h → h ≤ 1 → ε ≤ p →
        ‖mix D (responses D G r s h p) - ↑(angular D)‖ ≤ M*h := by
  choose G B hB he using fun i e => Gate.uniform hn ha hb (Front.separation D i e) hε
  obtain ⟨M,hM,hm⟩ := mixture D B hB
  refine ⟨G,M,hM,fun r s hr hs h p hh hu hp => ?_⟩
  exact hm h ⟨hh.le,hu⟩ _ (fun i e => he i e _ (hr i) _ (hs i) h p hh hp)

end Cone

end Polygon.Transfer.NormalForm
