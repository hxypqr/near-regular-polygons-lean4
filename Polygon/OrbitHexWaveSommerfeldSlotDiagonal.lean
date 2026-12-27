import Polygon.OrbitHexWaveSommerfeldSlotPacket

/-! Two exact conservation identities for a merged schedule.
The times sum to the original period. On the common frequency
diagonal all outer bands disappear, leaving one original cutoff. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Transfer Tail

namespace Schedule
variable {n : ℕ} (S : Schedule n)

lemma labels : List.ofFn S.label = S.cuts := by
  apply List.ext_getElem
  · rw [List.length_ofFn,S.length_eq]
  intro i hi hi'
  rw [List.getElem_ofFn]
  simp [label,List.getD,hi']

lemma sum_labels (f : TimeSlot → ℕ) :
    ∑ i, f (S.label i) = (S.cuts.map f).sum := by
  rw [← S.labels,List.map_ofFn,Fin.sum_ofFn]
  rfl

lemma duration_sum (t : ℝ) :
    ∑ i, (S.label i).instant t = (n:ℝ) * t := by
  simp_rw [TimeSlot.instant_eq]
  rw [← Finset.sum_mul,← Nat.cast_sum,S.sum_labels TimeSlot.width,S.duration]

lemma tests_sum : ∑ i, (S.label i).tests = 1 :=
  (S.sum_labels TimeSlot.tests).trans S.unique

end Schedule

lemma TimeSlot.bandpass_chi {C D : Cutoff} (H : Surrounds D C) (a : TimeSlot) (p : ℝ) :
    (a.bandpass C D).chi 3 p =
      D.chi 3 p ^ (a.width-a.tests) * C.chi 3 p ^ a.tests := by
  have hm := merge_inner H p
  cases a with
  | ordinary u =>
    cases u <;> simp [TimeSlot.bandpass,TimeSlot.width,TimeSlot.tests,Hold.tests,Hold.width,
      boost_chi,hm]
  | test b => cases b <;> simp [TimeSlot.bandpass,TimeSlot.width,TimeSlot.tests,hm]

end Polygon.Hexagon.Packet.Spectral.Window

namespace Polygon.Transfer.NormalForm.Sectors
open Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window

theorem slotFrequency_diagonal {n : ℕ} (S : Window.Schedule n)
    {C D : Cutoff} (H : Surrounds D C) (p : ℝ) :
    slotFrequency S C D (fun _ => p) = (C.chi 3 p : ℂ) := by
  unfold slotFrequency
  simp_rw [TimeSlot.bandpass_chi H,Complex.ofReal_mul,Complex.ofReal_pow]
  rw [Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,Finset.prod_pow_eq_pow_sum,
    S.tests_sum,pow_one]
  by_cases hn : C.band.weight p = 0
  · simp [Cutoff.chi,hn]
  rw [H.plateau p hn,Complex.ofReal_one,one_pow,one_mul]

end Polygon.Transfer.NormalForm.Sectors

