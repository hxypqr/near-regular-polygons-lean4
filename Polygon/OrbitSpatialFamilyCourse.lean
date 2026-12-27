import Polygon.OrbitSpatialFamilySegment

/-! # Chronological composition of the physical gated propagators -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Mesh
open Real Filter Topology Set MeasureTheory Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open Evolution Coherent.Moving Shear.Billiard Shear.Billiard.Angular
variable {N m : ℕ} [NeZero N] {R : Body} {hn : 3 ≤ N} {hR : Regular N R}
    {L : ℝ} {P : Subdivision hn hR L} {Y : Mesh P} {S : Window.Schedule (P.n+1)}
    {Z : Slab} {C D : Cutoff}

open scoped SchwartzMap


def courseTime (P : Subdivision hn hR L) (S : Window.Schedule (P.n+1))
    (I : List (Fin (S.degree+1))) : ℝ := (I.map (elapsed P S)).sum

theorem courseTime_pos {I : List (Fin (S.degree+1))} (hi : I ≠ []) :
    0 < courseTime P S I := by
  induction I with
  | nil => contradiction
  | cons i I ih =>
    have h := elapsed_pos (P:=P) S i
    rw [courseTime,List.map_cons,List.sum_cons]
    by_cases he : I = []
    · simpa [he] using h
    exact add_pos h (ih he)

def course (Y : Mesh P) (G : EvenFamily hn hR Y.A) (Z : Slab) (hc : Away C) (hd : Away D)
    (K : Body) (z : space N) (h : ℝ) (S : Window.Schedule (P.n+1))
    (a : Fin (S.degree+1) → Fin Y.A.count) (I : List (Fin (S.degree+1))) : Operators Ambient :=
  (I.reverse.map fun i => (G.m z (a i)).multiplier * Y.passes Z hc hd K h S i).prod

variable (G : EvenFamily hn hR Y.A) (Z : Slab) (hc : Away C) (hd : Away D)
    (K : Body) (z : space N) (h : ℝ) (S : Window.Schedule (P.n+1))
    (a : Fin (S.degree+1) → Fin Y.A.count) (i : Fin (S.degree+1))
    (I : List (Fin (S.degree+1)))

lemma course_cons :
    Y.course G Z hc hd K z h S a (i::I) =
    Y.course G Z hc hd K z h S a I * ((G.m z (a i)).multiplier * Y.passes Z hc hd K h S i) := by
  simp [course]

lemma course_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (K : Body) (z : space N) (h : ℝ)
      (a : Fin (S.degree+1) → Fin Y.A.count), ‖Y.course G Z hc hd K z h S a I‖ ≤ B := by
  obtain ⟨B,hB,hb⟩ := Y.steps_cap Z hc hd
  have hb' : 0 ≤ B := zero_le_one.trans hB
  refine ⟨B^I.length,by positivity,?_⟩
  intro K z h a
  induction I with
  | nil =>
    change ‖(1 : Operators Ambient)‖ ≤ B^0
    rw [pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by simp
  | cons i I ih =>
    rw [course_cons,List.length_cons,pow_succ]
    exact (norm_mul_le _ _).trans (mul_le_mul ih ((norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (G.m z (a i)).multiplier_bound).trans
        (hb (S.label i) K h))) (norm_nonneg _) (by positivity))

lemma course_budget {u v w : Ambient} {β γ : ℂ} {A : Operators Ambient}
    {M N B t : ℝ} (ha : ‖A‖ ≤ B)
    (hβ : ‖β‖ = 1) (hu : ‖u - β • v‖ ≤ M*t) (hv : ‖A v - γ • w‖ ≤ N*t) :
    ‖A u - (β*γ) • w‖ ≤ (B*M+N)*t := by
  rw [add_mul,mul_assoc B, mul_smul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (A (β • v)) _).trans (add_le_add ?_ ?_)
  · rw [← map_sub]
    exact (A.le_opNorm _).trans (mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha))
  rw [map_smul,← smul_sub,norm_smul,hβ,one_mul]
  exact hv

end Polygon.Transfer.NormalForm.Sectors.Mesh
