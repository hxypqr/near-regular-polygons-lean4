import Polygon.CornerRateKernelTests

/-! Translation of a planar smooth test into an enclosing disk.
The Laplacian commutes with translation, and Green's identity gives
the same Dirichlet energy for the translated function. -/
noncomputable section
namespace Polygon.CornerRate.Kernel
open Set Metric MeasureTheory

lemma lap_translate (u : Plane → ℝ) (z x : Plane) :
    Strict.lap (fun y => u (y+z)) x = Strict.lap u (x+z) := by
  have he (v : Plane → ℝ) (i : Fin 2) :
      Strict.D i (fun y => v (y+z)) = fun y => Strict.D i v (y+z) := by
    funext y
    rw [Strict.D, Strict.D, fderiv_comp_add_right]
  simp only [Strict.lap, Pi.add_apply, he]

lemma translate_smooth {u : Plane → ℝ} (hu : Trials.Smooth u) (z : Plane) :
    ∃ (A : Body) (v : Capacity.Dirichlet.functions A),
      (∀ x, Strict.lap v.val x = Strict.lap u (x+z)) ∧
      ‖(Strict.pair (Capacity.Dirichlet.smooth_mem v)).2‖ ^ 2 = ‖(Strict.pair hu).2‖ ^ 2 := by
  let w : Plane → ℝ := fun x => u (x+z)
  have hw : Trials.Smooth w :=
    ⟨hu.cd.comp (contDiff_id.add contDiff_const), hu.cp.comp_homeomorph (Homeomorph.addRight z)⟩
  have hc : IsCompact (tsupport w) := hw.cp
  obtain ⟨r, hr⟩ := hc.isBounded.subset_ball (0 : Plane)
  let R := max r 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  let A : Body := ⟨closedBall 0 R, isCompact_closedBall _ _, convex_closedBall _ _,
    ⟨0, ball_subset_interior_closedBall (mem_ball_self hR)⟩⟩
  have hs : tsupport w ⊆ interior A.pts :=
    hr.trans ((ball_subset_ball (le_max_left _ _)).trans ball_subset_interior_closedBall)
  refine ⟨A, ⟨w, hw, hs⟩, lap_translate u z, ?_⟩
  change ‖(Strict.pair hw).2‖ ^ 2 = _
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Strict.green_smooth,
    Strict.green_smooth, Strict.mass_inner, Strict.mass_inner]
  simp only [w, lap_translate]
  exact congrArg Neg.neg (integral_add_right_eq_self (fun x => u x * Strict.lap u x) z)

end Polygon.CornerRate.Kernel

