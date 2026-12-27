import Polygon.OrbitHexWaveSommerfeldDirectionsJets

/-! Planar smoothness of masks and uniform bounds for the true derivatives
in the ambient metric. The estimates do not require separation from side walls. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Annulus
open Real Filter Topology Set Metric MeasureTheory CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral OrbitMark OrbitFactor
open scoped ContDiff
variable {n J : ℕ} [NeZero n] {a b : ℝ} {S : Finset ℝ}
open Tail.Fan
variable {r R δ : ℝ} {x : Plane} {z : space n} {i : Fin n}

def liftAngle (z : space n) (i : Fin n) (f : ℝ → ℝ) : Plane → ℂ :=
  fun x => (f (Sector.azimuth (centerFrame z i x)) : ℂ)

lemma frame_smooth (z : space n) (i : Fin n) :
    ContDiff ℝ ∞ (centerFrame z i) :=
  (frame (theta z i)).toContinuousLinearMap.contDiff.comp (contDiff_id.sub contDiff_const)

lemma liftAngle_model (f : ℝ → ℝ) (hd : δ ∈ Ioo (0:ℝ) π)
    (hx : centerFrame z i x ∈ Sector.cone δ) :
    liftAngle z i f =ᶠ[𝓝 x] Complex.ofRealLI ∘ ((f ∘ branch) ∘ centerFrame z i) := by
  filter_upwards [(frame_smooth z i).continuous.continuousAt.eventually
    ((Sector.cone_open δ).eventually_mem hx)] with y hy
  simp only [liftAngle,Function.comp_apply,Complex.ofRealLI_apply,branch_eq hd hy]

lemma liftAngle_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : δ ∈ Ioo (0:ℝ) π)
    (hx : centerFrame z i x ∈ Sector.cone δ) :
    ContDiffAt ℝ ∞ (liftAngle z i f) x := by
  apply ContDiffAt.congr_of_eventuallyEq _ (liftAngle_model f hd hx)
  exact Complex.ofRealLI.toContinuousLinearMap.contDiff.contDiffAt.comp x
    ((hf.contDiffAt.comp _ (branch_smooth (cone_polar hx))).comp x
      (frame_smooth z i).contDiffAt)

lemma frame_norm (z : space n) (i : Fin n) (g : Plane → ℝ) (x : Plane) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (g ∘ centerFrame z i) x‖ =
      ‖iteratedFDeriv ℝ k g (centerFrame z i x)‖ := by
  let A := frame (theta z i)
  let e := LinearIsometryEquiv.ofSurjective A
    (LinearMap.surjective_of_injective (f:=A.toLinearMap) A.injective)
  let c := point (i+1) z
  change ‖iteratedFDeriv ℝ k (fun y => (g ∘ e) (y-c)) x‖ =
    ‖iteratedFDeriv ℝ k g (e (x-c))‖
  rw [iteratedFDeriv_comp_sub,e.norm_iteratedFDeriv_comp_right]

lemma liftAngle_norm {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (hd : δ ∈ Ioo (0:ℝ) π)
    (hx : centerFrame z i x ∈ Sector.cone δ) (k : ℕ) :
    ‖iteratedFDeriv ℝ k (liftAngle z i f) x‖ =
      ‖iteratedFDeriv ℝ k (f ∘ branch) (centerFrame z i x)‖ := by
  have hc : ContDiffAt ℝ ∞ ((f ∘ branch) ∘ centerFrame z i) x :=
    (hf.contDiffAt.comp _ (branch_smooth (cone_polar hx))).comp x
      (frame_smooth z i).contDiffAt
  rw [((liftAngle_model f hd hx).iteratedFDeriv (𝕜:=ℝ) k).eq_of_nhds,
    Complex.ofRealLI.norm_iteratedFDeriv_comp_left hc
      (show (k : ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top),
    frame_norm]

theorem liftAngle_bound (hr : 0 < r) (R : ℝ) (B : ℕ → ℝ) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a ∈ Ioc (0:ℝ) 1, ∀ f, Strict.Uniform a B f →
      ∀ (z : space n) (i : Fin n) (x : Plane), ∀ δ ∈ Ioo (0:ℝ) π,
        centerFrame z i x ∈ Sector.cone δ → r ≤ ‖centerFrame z i x‖ →
        ‖centerFrame z i x‖ ≤ R →
        ‖iteratedFDeriv ℝ k (liftAngle z i f) x‖ ≤ C*(a⁻¹)^k := by
  obtain ⟨C,hC,hc⟩ := branch_mask_bound hr R B k
  refine ⟨C,hC,fun a ha f hf z i x δ hd hx h₀ h₁ => ?_⟩
  rw [liftAngle_norm hf.smooth hd hx]
  exact hc _ ha _ hf _ (cone_left hx).le h₀ h₁

end Polygon.Transfer.NormalForm.Sectors.Annulus

