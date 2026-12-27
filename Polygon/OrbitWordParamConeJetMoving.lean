import Polygon.OrbitWordParamConeJetBare

/-! # Smooth dependence of the exact physical aperture on the marked polygon and both points -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Filter Topology Set Metric OrbitMark OrbitFactor Tail.Fan Tangential CornerRate
open Cone Cone.Slab Hexagon.Packet Hexagon.Packet.Spectral
open scoped ContDiff
variable {N : ℕ} [NeZero N] {z : space N} {i : Fin N} {K : Body} {x y : Plane}

abbrev SceneDomain (n : ℕ) := space n × Plane × Plane

def siteScene (i : Fin N) (u : SceneDomain N) : Scene :=
  (Tail.Fan.delta u.1 i,centerFrame u.1 i u.2.1,centerFrame u.1 i u.2.2)

lemma siteScene_length (u : SceneDomain N) :
    opticalLength (siteScene i u) = cornerTime u.1 i u.2.1 u.2.2 := by
  simp [siteScene,opticalLength,point_lens,cornerTime]

lemma siteScene_front (W : Slab) (u : SceneDomain N) :
    W.principalFront (siteScene i u) =
      ↑(tipCoefficient i u.2.1 u.2.2 u.1) * W.windowWeight (cornerTime u.1 i u.2.1 u.2.2) := by
  simp only [siteScene,principalFront,Slab.initial,reads,tipCoefficient,cornerTime,
    readings,physicalRays,point_lens,Complex.real_smul,Complex.ofReal_sub,
    Complex.ofReal_div,Complex.ofReal_inv]
  ring

lemma siteScene_inside (G : Tail.Fan.NormalData K z) (hx : x ∈ interior K.pts)
    (hy : y ∈ interior K.pts) : Inside (siteScene i (z,x,y)) :=
  ⟨G.gap i,(in_sector G i x).mp (interior_mono (body_sector G _) hx),
    (in_sector G i y).mp (interior_mono (body_sector G _) hy)⟩

private lemma smooth_frame {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {θ : E → ℝ} {v : E → Plane}
    (hθ : ContDiffAt ℝ ∞ θ u) (hv : ContDiffAt ℝ ∞ v u) :
    ContDiffAt ℝ ∞ (fun q => CornerRate.frame (θ q) (v q)) u := by
  have hv' (a : Fin 2) : ContDiffAt ℝ ∞ (fun q => v q a) u :=
    (EuclideanSpace.proj a : Plane →L[ℝ] ℝ).contDiff.contDiffAt.comp u hv
  have hf {φ : E → ℝ} (hp : ContDiffAt ℝ ∞ φ u) :
      ContDiffAt ℝ ∞ (fun q => Tangential.face (φ q) (v q)) u :=
    (hp.cos.mul (hv' 0)).add (hp.sin.mul (hv' 1))
  have he : (fun q => CornerRate.frame (θ q) (v q)) = fun q =>
      Construction.xy (Tangential.face (θ q) (v q)) (tangent (θ q) (v q)) := by
    funext q
    apply PiLp.ext
    intro a
    fin_cases a
    · exact (Construction.xy_zero _ _).symm
    · exact (Construction.xy_one _ _).symm
  rw [he]
  exact ((hf hθ).smul contDiffAt_const).add
    ((hf (hθ.add contDiffAt_const)).smul contDiffAt_const)

theorem siteScene_smooth (hn : 3 ≤ N) (i : Fin N) :
    ∀ᶠ z in 𝓝 (0:space N), ∀ x y : Plane, ContDiffAt ℝ ∞ (siteScene i) (z,x,y) := by
  filter_upwards [(theta_analytic hn i).eventually_analyticAt,
    (delta_analytic hn i).eventually_analyticAt] with z ht hd x y
  let u : SceneDomain N := (z,x,y)
  have hp : ContDiffAt ℝ ∞ (point (i+1)) z :=
    contDiffAt_const.add (read (i+1)).contDiff.contDiffAt
  have hθ := ht.contDiffAt (n:=∞)
  exact (hd.contDiffAt.comp u contDiffAt_fst).prodMk
    ((smooth_frame (hθ.comp u contDiffAt_fst)
      (contDiffAt_snd.fst.sub (hp.comp u contDiffAt_fst))).prodMk
    (smooth_frame (hθ.comp u contDiffAt_fst)
      (contDiffAt_snd.snd.sub (hp.comp u contDiffAt_fst))))

end Polygon.Transfer.NormalForm.Sectors
