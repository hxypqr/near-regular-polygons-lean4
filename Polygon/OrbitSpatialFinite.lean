import Polygon.OrbitHexWaveSommerfeldSchedule

/-! # Finiteness of all schedules for a fixed total duration -/
namespace Polygon.Hexagon.Packet.Spectral.Window

deriving instance Fintype for Hold
deriving instance Fintype for TimeSlot

theorem Schedule.length_le {n : ℕ} (S : Schedule n) : S.cuts.length ≤ n := by
  have he (l : List TimeSlot) : l.length ≤ (l.map TimeSlot.width).sum := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons,List.map_cons,List.sum_cons]
      exact (Nat.add_comm ..).le.trans (Nat.add_le_add (width_bounds a).1 ih)
  exact (he S.cuts).trans_eq S.duration

instance (n : ℕ) : Finite (Schedule n) := by
  let X := {l : List TimeSlot | l.length ≤ n}
  haveI : Finite X := (List.finite_length_le TimeSlot n).to_subtype
  let f : Schedule n → X :=
    fun S => ⟨S.cuts,S.length_le⟩
  apply Finite.of_injective f
  intro A B h
  have hh : A.cuts = B.cuts := congrArg Subtype.val h
  cases A
  cases B
  congr

end Polygon.Hexagon.Packet.Spectral.Window
