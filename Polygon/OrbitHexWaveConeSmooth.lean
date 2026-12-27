import Polygon.OrbitHexWaveConeSchwartz

/-! Construct a compact window family from a jointly smooth ordinary
amplitude on parameter, deformation and normal variables. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Front
open Real Filter Topology
open scoped SchwartzMap ContDiff
open Quadratic

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {S : Set Z}
    {K : Set Quadratic.E} {δ : ℝ}
    {f : Z × ℝ → Quadratic.E → ℂ} (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hK : IsCompact K) (hs : ∀ z, tsupport (f z) ⊆ K)

def Symbols.ofSmooth (S : Set Z) (hd : 0 < δ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hK : IsCompact K) (hs : ∀ z, tsupport (f z) ⊆ K) : Symbols S where
  δ := δ
  pos := hd
  symbol θ t := smoothLift hf hK hs (θ.val,t)
  smooth := ((smoothLift_continuous hf hK hs).comp
    (show Continuous (fun p : S × ℝ => (p.1.val,p.2)) by fun_prop)).continuousOn
  diff θ t _ := (hf.comp
    (show ContDiff ℝ ∞ (fun u : ℝ => ((θ.val,u),(0:Quadratic.E))) by fun_prop)).differentiable
      (by simp) t
  regular := by
    have ha : ContDiff ℝ ∞ (Function.uncurry
        (fun z : Z × ℝ => fun u => f (z.1,u) 0)) :=
      hf.comp (show ContDiff ℝ ∞
        (fun z : (Z × ℝ) × ℝ => ((z.1.1,z.2),(0:Quadratic.E))) by fun_prop)
    have he := ha.fderiv_apply (show ContDiff ℝ ∞ (@Prod.snd Z ℝ) from contDiff_snd)
      (show ContDiff ℝ ∞ (fun _ : Z × ℝ => (1:ℝ)) from contDiff_const) (by simp)
    exact (he.continuous.comp
      (show Continuous (fun p : S × ℝ => (p.1.val,p.2)) by fun_prop)).continuousOn

lemma Symbols.ofSmooth_apply {S : Set Z} (hd : 0 < δ)
    (hf : ContDiff ℝ ∞ (Function.uncurry f))
    (hK : IsCompact K) (hs : ∀ z, tsupport (f z) ⊆ K)
    (θ : S) (t : ℝ) (x : Quadratic.E) :
    (ofSmooth S hd hf hK hs).symbol θ t x = f (θ.val,t) x := rfl

end Polygon.Hexagon.Packet.Front
