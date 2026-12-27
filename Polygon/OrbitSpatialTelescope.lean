import Polygon.OrbitSpatialTraceError
import Polygon.OrbitSpatialSchedule

/-! # Replacing the propagators one by one inside the trace -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Transfer NormalForm.Cone
variable {σ : ℝ} {C D : Cutoff} {W Z : Slab} {t : ℝ}

def waveOp (W : Slab) (hc : Away C) (t : ℝ) : OperatorFamily :=
  fun K h => padded K (smooth K W hc h t)

theorem waveOp_bound (W : Slab) (hc : Away C) (t : ℝ) :
    UniformBound (waveOp W hc t) := by
  refine ⟨max (cap W hc) 0,le_max_right ..,fun K h => ?_⟩
  exact ((padded_bound _ _).trans (smooth_norm W hc K h t)).trans (le_max_left ..)

def propagate (f : TimeSlot → OperatorFamily) (M : Operators Ambient)
    (l : List TimeSlot) : OperatorFamily := fun K h => (l.map (fun a => f a K h * M)).prod

lemma propagate_cons (f : TimeSlot → OperatorFamily) (M : Operators Ambient)
    (a : TimeSlot) (l : List TimeSlot) :
    propagate f M (a::l) = f a * (fun _ _ => M) * propagate f M l := rfl

variable {f g : TimeSlot → OperatorFamily}

theorem propagate_bound (hf : ∀ i, UniformBound (f i)) (M : Operators Ambient)
    (l : List TimeSlot) : UniformBound (propagate f M l) := by
  induction l with
  | nil => exact uniform_fixed 1
  | cons a l ih => exact ((hf a).mul (uniform_fixed M)).mul ih

theorem propagate_error (hf : ∀ i, UniformBound (f i)) (hg : ∀ i, UniformBound (g i))
    (he : ∀ i, TraceError σ (f i) (g i)) (M : Operators Ambient) (l : List TimeSlot) :
    TraceError σ (propagate f M l) (propagate g M l) := by
  induction l with
  | nil => exact TraceError.refl _ _
  | cons a l ih =>
    rw [propagate_cons,propagate_cons]
    exact (((he a).right (uniform_fixed M)).right (propagate_bound hf M l)).trans
      (ih.left ((hg a).mul (uniform_fixed M)))

def doubleSteps (W Z : Slab) (hc : Away C) (hd : Away D) (t : ℝ) : TimeSlot → OperatorFamily
  | .ordinary .empty => waveOp W hd t
  | .ordinary .wide => waveOp Z (boost_away hd 1) (t+t)
  | .ordinary .final => waveOp Z hc (t+t)
  | .test false => waveOp W hc t
  | .test true => waveOp Z hc (t+t)

theorem doubles_bound (W Z : Slab) (hc : Away C) (hd : Away D) (t : ℝ)
    (i : TimeSlot) : UniformBound (doubleSteps W Z hc hd t i) := by
  cases i with
  | ordinary p => cases p <;> exact waveOp_bound _ _ _
  | test u => cases u <;> exact waveOp_bound _ _ _

end Polygon.Hexagon.Packet.Spectral.Window
