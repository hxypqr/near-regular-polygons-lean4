import Polygon.OrbitGramRay

/-! # Equal first variations from saturation of a distance inequality -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal OrbitMark OrbitFactor Shear Shear.Billiard Shear.Billiard.Angular
open Cone Cone.Slab Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


omit [NeZero n] in
lemma equal_derivative {f g : space n → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0)
    (h : ∀ z, |f z - g z| ≤ |f 0 - g 0|) :
    fderiv ℝ f 0 = fderiv ℝ g 0 := by
  apply sub_eq_zero.mp
  rw [← fderiv_sub hf hg]
  rcases le_total 0 (f 0 - g 0) with he | he
  · have hm : IsLocalMax (f - g) 0 := Eventually.of_forall fun z =>
      ((le_abs_self _).trans (h z)).trans_eq (abs_of_nonneg he)
    exact hm.fderiv_eq_zero
  · have hm : IsLocalMin (f - g) 0 := Eventually.of_forall fun z => by
      change f 0 - g 0 ≤ f z - g z
      have ha := (abs_le.mp (h z)).1
      rwa [abs_of_nonpos he,neg_neg] at ha
    exact hm.fderiv_eq_zero

def slide (G : CornerPlan e T X) (i : Fin (k+1)) (s t : ℝ) (z : space n) :=
  Beam.pathLength (beams e T X) G.cutsᶜ z G.image i
    (X (previous i) + s • G.leaving (previous i)) (X i + t • G.entering i)

lemma Located.slide_dist (H : G.Located R) (i : Fin (k+1)) (s t : ℝ) (z : space n) :
    |G.slide i s t z - G.slide i s 0 z| ≤ |t| ∧
    |G.slide i s 0 z - G.slide i 0 0 z| ≤ |s| := by
  have hd {a v : Plane} {r : ℝ} (hv : ‖v‖ = 1) : dist (a+r • v) a = |r| := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_eq_abs]
  have hl : ‖G.leaving (previous i)‖ = 1 :=
    unit_norm (sub_ne_zero.mpr (H.ne_after _).symm)
  simp only [slide,Beam.pathLength,zero_smul,add_zero]
  split
  · unfold trail
    refine ⟨(abs_dist_sub_le _ _ _).trans_eq ?_,?_⟩
    · rw [IsometryEquiv.dist_eq]
      exact hd (H.unit i)
    · rw [dist_comm _ (X (previous i)+_),dist_comm _ (X (previous i))]
      exact (abs_dist_sub_le _ _ _).trans_eq (hd hl)
  · simp only [cornerTime,add_sub_add_left_eq_sub,add_sub_add_right_eq_sub]
    exact ⟨(abs_dist_sub_le _ _ _).trans_eq (hd (H.unit i)),
      (abs_dist_sub_le _ _ _).trans_eq (hd hl)⟩

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

