import Polygon.OrbitSpatialRaw
import Polygon.OrbitHexWaveSommerfeldMergeAbsolute

/-! # Replacement by a single propagator on each interval -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Transfer NormalForm.Cone
variable {σ : ℝ} {C D : Cutoff} {W Z : Slab} {t : ℝ}

theorem slot_error (hc : Away C) (hd : Surrounds D C)
    (hw : W.Captures t) (hz : Z.Captures (t+t)) (hσ : 0 < σ) (i : TimeSlot) :
    TraceError σ (rawSteps W hc hd.away t i) (doubleSteps W Z hc hd.away t i) := by
  cases i with
  | ordinary p =>
    cases p with
    | empty => rw [rawSteps_single]; exact TraceError.refl _ _
    | wide =>
      exact (merge_outer D).trace_absolute hd.away hd.away (boost_away hd.away 1) hw hw hz hσ
    | final => exact (merge_inner hd).flip.trace_absolute hc hd.away hc hw hw hz hσ
  | test v =>
    cases v
    · exact TraceError.refl _ _
    · exact (merge_inner hd).trace_absolute hd.away hc hc hw hw hz hσ

theorem schedule_error (hc : Away C) (hd : Surrounds D C)
    (hw : W.Captures t) (hz : Z.Captures (t+t)) (hσ : 0 < σ)
    (M : Operators Ambient) (l : List TimeSlot) :
    TraceError σ (propagate (rawSteps W hc hd.away t) M l)
      (propagate (doubleSteps W Z hc hd.away t) M l) :=
  propagate_error (raw_bound W hc hd.away t) (doubles_bound W Z hc hd.away t)
    (slot_error hc hd hw hz hσ) M l

end Polygon.Hexagon.Packet.Spectral.Window
