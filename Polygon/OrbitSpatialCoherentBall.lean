import Polygon.OrbitSpatialCoherentEnvelope

/-! # From pointwise derivatives on the unit disk to compact-envelope norms -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Coherent
open MeasureTheory Set Filter Topology Real FourierTransform
open Hexagon.Packet Hexagon.Packet.Spectral
open scoped InnerProductSpace ComplexConjugate


open Metric
open scoped ContDiff
variable {a : Plane → ℂ} {d : ℕ} {M : ℝ}

def disk := closedBall (0:Plane) 1

structure BallJets (a : Plane → ℂ) (d : ℕ) (M : ℝ) : Prop where
  smooth : ContDiff ℝ ∞ a
  supported : tsupport a ⊆ disk
  bound : ∀ j ≤ d, ∀ x ∈ disk, ‖iteratedFDeriv ℝ j a x‖ ≤ M

lemma BallJets.compact (ha : BallJets a d M) : HasCompactSupport a :=
  (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure ha.supported

theorem BallJets.envelope (ha : BallJets a d M) :
    Envelope a d (volume.real disk * M) := by
  refine ⟨ha.smooth,ha.compact,fun j hj => ?_⟩
  have hi : Integrable (fun x => ‖iteratedFDeriv ℝ j a x‖) := by
    simpa only [pow_zero,one_mul] using!
      (ha.compact.toSchwartzMap ha.smooth).integrable_pow_mul_iteratedFDeriv volume 0 j
  have hs : MeasurableSet disk := measurableSet_closedBall
  have ht : volume disk ≠ ⊤ := (isCompact_closedBall _ _).measure_lt_top.ne
  have he : Integrable (disk.indicator (fun _ => M)) :=
    (integrable_indicator_iff hs).mpr (integrableOn_const ht)
  refine (integral_mono hi he ?_).trans ?_
  · intro x
    by_cases hx : x ∈ disk
    · rw [indicator_of_mem hx]
      exact ha.bound j hj x hx
    have hz : iteratedFDeriv ℝ j a x = 0 := by
      by_contra hn
      exact hx (ha.supported (support_iteratedFDeriv_subset j hn))
    simp only [indicator_of_notMem hx,hz,norm_zero,le_refl]
  rw [integral_indicator hs,setIntegral_const,smul_eq_mul]

end Polygon.Transfer.NormalForm.Sectors.Coherent
