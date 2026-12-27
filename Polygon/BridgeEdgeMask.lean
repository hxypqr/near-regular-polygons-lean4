import Polygon.BridgeEdgeFrame

/-! # Smooth compactly supported tests localized in a moving side frame -/

noncomputable section
namespace Polygon
namespace SideKernel.Edge
open Capacity Capacity.Side Capacity.Dirichlet Set Filter Topology Metric Real
open scoped ContDiff RealInnerProductSpace

def depth (c v p : Plane) := ⟪v,c⟫ - ⟪v,p⟫
def coords (c v p : Plane) := (axialCoord c v p,depth c v p)

variable {c v p : Plane} {a b : ℝ} {χ : ℝ → ℝ} {B : ContDiffBump (0:ℝ)}

lemma inverse_frame (hv : ‖v‖ = 1) (c : Plane) (y : ℝ × ℝ) :
    coords c v (frame c v y) = y := by
  rcases y with ⟨x,y⟩
  simp only [coords,axialCoord_frame hv,depth,frame_dot hv,sub_sub_cancel]

lemma frame_inverse (hv : ‖v‖ = 1) (c p : Plane) :
    frame c v (coords c v p) = p := by
  have hh := axes_expand hv (p-c)
  rw [real_inner_comm (turn v) (p-c),inner_neg_right,real_inner_comm v (p-c),inner_sub_right v,
    neg_sub] at hh
  simp only [frame,coords,axialCoord,depth,add_sub_cancel_left]
  rw [add_sub_assoc,← hh,add_sub_cancel]

def test (χ : ℝ → ℝ) (B : ContDiffBump (0:ℝ)) (c v p : Plane) :=
  χ (axialCoord c v p) * B (depth c v p)

def mask (χ : ℝ → ℝ) (B : ContDiffBump (0:ℝ)) (c v p : Plane) :=
  (test χ B c v p)^2

lemma test_smooth (hc : ContDiff ℝ ∞ χ) (B : ContDiffBump (0:ℝ)) :
    ContDiff ℝ ∞ (fun z : (Plane × Plane) × Plane => test χ B z.1.1 z.1.2 z.2) := by
  have ht : ContDiff ℝ ∞ turn := by
    have hl : IsLinearMap ℝ turn := by
      constructor
      · intro x y; ext i; fin_cases i <;> simp [turn,add_comm]
      · intro c x; ext i; fin_cases i <;> simp [turn]
    exact hl.mk' turn |>.toContinuousLinearMap.contDiff
  apply ContDiff.mul
  · apply hc.comp
    exact contDiff_const.add ((ht.comp (contDiff_snd.comp contDiff_fst)).inner ℝ
      (contDiff_snd.sub (contDiff_fst.comp contDiff_fst)))
  apply B.contDiff.comp
  exact ((contDiff_snd.comp contDiff_fst).inner ℝ (contDiff_fst.comp contDiff_fst)).sub
    ((contDiff_snd.comp contDiff_fst).inner ℝ contDiff_snd)

lemma test_coord (hv : ‖v‖ = 1) (c : Plane) (x y : ℝ) :
    test χ B c v (frame c v (x,y)) = χ x * B y := by
  simp [test,depth,axialCoord_frame hv,frame_dot hv]

lemma mask_support (hs : tsupport χ ⊆ Ioo a b) (h : p ∈ tsupport (mask χ B c v)) :
    axialCoord c v p ∈ Ioo a b ∧ |depth c v p| ≤ B.rOut := by
  have H : tsupport (mask χ B c v) ⊆ axialCoord c v ⁻¹' tsupport χ ∩
      depth c v ⁻¹' closedBall 0 B.rOut := by
    apply closure_minimal
    · intro p hp
      have hh : (χ (axialCoord c v p) * B (depth c v p))^2 ≠ 0 := hp
      exact ⟨subset_tsupport χ (fun he => by simp [he] at hh),ball_subset_closedBall
        (mem_ball.mpr (lt_of_not_ge fun he => by simp [B.zero_of_le_dist he] at hh))⟩
    exact (isClosed_tsupport χ |>.preimage (show Continuous (axialCoord c v) by
      unfold axialCoord;fun_prop)).inter
      (isClosed_closedBall.preimage (show Continuous (depth c v) by unfold depth;fun_prop))
  exact ⟨hs (H h).1,by simpa [Real.dist_eq] using mem_closedBall.mp (H h).2⟩

lemma mask_smooth (hc : ContDiff ℝ ∞ χ) (hs : tsupport χ ⊆ Ioo a b)
    (hv : ‖v‖ = 1) (c : Plane) (B : ContDiffBump (0:ℝ)) :
    Trials.Smooth (mask χ B c v) := by
  refine ⟨((test_smooth hc B).comp (contDiff_const (c:=(c,v)) |>.prodMk
    (contDiff_id (E:=Plane)))).pow 2,?_⟩
  have hk : IsCompact (Icc a b ×ˢ closedBall (0:ℝ) B.rOut) :=
    isCompact_Icc.prod (isCompact_closedBall ..)
  apply (hk.image (frame_cont c v)).of_isClosed_subset (isClosed_tsupport _)
  intro p hp
  obtain ⟨h₁,h₂⟩ := mask_support hs hp
  refine ⟨coords c v p,⟨Ioo_subset_Icc_self h₁,?_⟩,frame_inverse hv c p⟩
  simpa [coords,mem_closedBall,Real.dist_eq] using h₂

end SideKernel.Edge
end Polygon
