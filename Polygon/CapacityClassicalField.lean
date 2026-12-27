import Polygon.CapacityLipGradient
import Polygon.CapacityFrameDerivative

/-! Classical derivatives of a Lipschitz representative of a
Dirichlet function agree with its actual weak field in side coordinates. -/
noncomputable section
namespace Polygon.Capacity.Dirichlet
open Set Filter MeasureTheory Side
open scoped Topology NNReal RealInnerProductSpace

variable {A : Body} {w : space A} {G : Plane → ℝ} {C : ℝ≥0}

lemma zero_outside (hG : LipschitzWith C G) (hw : ∀ᵐ p ∂volume, G p = inclusion A w p) :
    ∀ p ∉ interior A.pts, G p = 0 := by
  have ho : IsOpen A.ptsᶜ := A.compact.isClosed.isOpen_compl
  have ha : G =ᵐ[volume.restrict A.ptsᶜ] (fun _ => (0:ℝ)) := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [hw,Strict.vanish (pair_mem w)] with p hp hx hn
    exact hp.trans (hx (fun h => hn (interior_subset h)))
  have he := Measure.eqOn_open_of_ae_eq ha ho hG.continuous.continuousOn continuousOn_const
  intro p hp
  exact he.closure hG.continuous continuous_const (by rw [closure_compl]; exact hp)

lemma classical_field {c v : Plane} (hv : ‖v‖ = 1)
    (hG : LipschitzWith C G) (hw : ∀ᵐ p ∂volume, G p = inclusion A w p)
    (s : Set (ℝ × ℝ)) :
    ∀ᵐ y ∂(volume.prod volume).restrict s, w.val (frame c v y) =
      deriv (fun t => G (frame c v (t,y.2))) y.1 • turn v -
        deriv (fun t => G (frame c v (y.1,t))) y.2 • v := by
  have hf := (frame_volume c hv).1.quasiMeasurePreserving
  apply ae_restrict_of_ae
  filter_upwards [hf.ae (lip_gradient hG (w := w) (hw.mono fun p hp => hp.symm)),
    hf.ae hG.ae_differentiableAt] with y hy hh
  obtain ⟨hx,hz⟩ := frame_partial (x := y.1) (y := y.2) hh
  rw [hy,hx.deriv,hz.deriv]
  exact axes_expand hv _

end Polygon.Capacity.Dirichlet
