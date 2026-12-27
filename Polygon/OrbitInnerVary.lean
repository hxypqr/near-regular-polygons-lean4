import Polygon.OrbitInnerTwist
import Polygon.OrbitInnerGrid
import Polygon.OrbitShearMoment

/-! # Varying every inner parameter at fixed angular weights -/
noncomputable section
namespace Polygon.Transfer.Shear
open Module OrbitMark OrbitMark.Closing Wave Set Filter Topology
variable {n m r k d : ℕ} [NeZero n] [NeZero r] {A : Piece n → Prop}
    {R : Body} {hn : 3 ≤ n} {hR : Regular n R}
    {F G : Fin m → Label n A} {D : Fin k → Order n r (Fin m)}

def Label.MatchesAt (L K : Label n A) (y : ℝ) :=
  L.chord = K.chord ∧ L.j = K.j ∧ L.word = K.word ∧
    if L.chord then L.b = K.b else y = (K.b:ℝ)⁻¹

theorem Label.MatchesAt.exact_form {L K : Label n A} {y : ℝ}
    (h : L.MatchesAt K y) (t : ℝ) : L.vary t y = K.form t := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  by_cases hc : L.chord = true
  · rw [if_pos hc] at h₄
    rw [vary,if_pos hc]
    simp only [form,exponent,numerator,h₁,h₂,h₃,h₄]
  · rw [if_neg hc] at h₄
    rw [h₄,← K.vary_at t K.positive]
    simp only [vary,numerator,if_neg (show ¬ K.chord = true by rwa [← h₁]),h₁,h₂,h₃]

namespace Order
variable (O : Order n r (Fin m))

def varied (F : Fin m → Label n A) (p y : Fin m → ℝ) : Dual ℝ ↥(space n) :=
  ∑ i, ((F i).vary (p i) (y i)).comp (action n (O.symm i)⁻¹)

omit [NeZero r] in
lemma match_varied {y : Fin m → ℝ} (h : ∀ i, (F i).MatchesAt (G i) (y i)) (p : Fin m → ℝ) :
    O.varied F p y = O.covector G p := by
  unfold varied covector
  exact Finset.sum_congr rfl fun i _ => by rw [(h i).exact_form]

omit [NeZero r] in
theorem varied_clear (F : Fin m → Label n A) (p y : Fin m → ℝ)
    (i : Fin m) (hi : y i ≠ 0) :
    ClearAt (y i) (fun t x => O.varied F p (Function.update y i t) x) := by
  simp only [varied,LinearMap.sum_apply,LinearMap.comp_apply]
  apply ClearAt.sum Finset.univ (f := fun j t x =>
    (F j).vary (p j) (Function.update y i t j) (action n (O.symm j)⁻¹ x))
  intro j _
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
    exact ((F i).clear_vary (p i) hi).comp (action n (O.symm i)⁻¹)
  · simp only [Function.update_of_ne h]
    exact ClearAt.const _

omit [NeZero r] in
theorem continue_inner (F : Fin m → Label n A) (D : Fin k → Order n r (Fin m))
    (w : Fin k → ℝ) (p : Fin m → ℝ) (B : ℕ)
    (hw : ∀ y : Fin m → ℝ, (∀ i, ∃ b : ℕ, B ≤ b ∧ y i = (b:ℝ)⁻¹) →
      ∃ G : Fin m → Label n A, (∀ i, (F i).MatchesAt (G i) (y i)) ∧
        BandProof hn hR d (moment w (fun i => (D i).covector G p) d))
    (y : Fin m → ℝ) (hy : ∀ i, y i ≠ 0) :
    BandProof hn hR d (moment w (fun i => (D i).varied F p y) d) := by
  refine BandProof.inner_grid (fun y => moment w (fun i => (D i).varied F p y) d)
    B (fun _ => moment_degree _ _ _) ?_ ?_ y hy
  · intro i z hz
    exact ClearAt.sum Finset.univ
      (f := fun j t x => w j * ((D j).varied F p (Function.update z i t) x)^d)
      fun j _ => (ClearAt.const _).mul (((D j).varied_clear F p z i hz).pow d)
  · intro z h
    obtain ⟨G,hg,ht⟩ := hw z h
    have he : (fun i => (D i).varied F p z) = fun i => (D i).covector G p :=
      funext fun i => (D i).match_varied hg p
    rwa [he]

end Order
end Polygon.Transfer.Shear
