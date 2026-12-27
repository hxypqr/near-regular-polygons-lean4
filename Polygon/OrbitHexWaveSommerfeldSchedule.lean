import Polygon.OrbitSpatialTelescope

/-! Passing from a legal time schedule to its finite ordered list of
operator labels. The total number of primitive steps controls length
even after every possible adjacent pair has been fused. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail Transfer NormalForm.Cone

namespace TimeSlot

def aperture (W Z : Slab) (i : TimeSlot) : Slab := if i.width = 1 then W else Z

def instant (t : ℝ) (i : TimeSlot) : ℝ := if i.width = 1 then t else t+t

def bandpass (C D : Cutoff) : TimeSlot → Cutoff
  | .ordinary .empty => D
  | .ordinary .wide => boost D 1
  | .ordinary .final | .test _ => C

lemma bandpass_away {C D : Cutoff} (hc : Away C) (hd : Away D) (i : TimeSlot) :
    Away (i.bandpass C D) := by
  cases i with
  | ordinary p => cases p
                  · exact hd
                  · exact boost_away hd 1
                  · exact hc
  | test => exact hc

lemma instant_eq (t : ℝ) (i : TimeSlot) : i.instant t = i.width * t := by
  cases i with
  | ordinary p => cases p <;> norm_num [instant,width,Hold.width,two_mul]
  | test b => cases b <;> norm_num [instant,width,two_mul]

lemma wave_eq (W Z : Slab) {C D : Cutoff} (hc : Away C) (hd : Away D)
    (t : ℝ) (i : TimeSlot) (K : Body) (h : ℝ) :
    doubleSteps W Z hc hd t i K h =
      padded K (smooth K (i.aperture W Z) (i.bandpass_away hc hd) h (i.instant t)) := by
  cases i with
  | ordinary p => cases p <;> rfl
  | test b => cases b <;> rfl

end TimeSlot

namespace Schedule

variable {n : ℕ} (S : Schedule n)

def degree : ℕ := S.cuts.length - 1

lemma enough (hn : 3 ≤ n) : 1 ≤ S.degree := by
  have hs (l : List TimeSlot) : (l.map TimeSlot.width).sum ≤ 2*l.length := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons]
      have hi := (width_bounds i).2
      omega
  have h := hs S.cuts
  rw [S.duration] at h
  unfold degree
  omega

lemma length_eq : S.cuts.length = S.degree + 1 := by
  have h : S.cuts ≠ [] := by
    intro h
    have he := S.unique
    simp [h] at he
  have hp := List.length_pos_of_ne_nil h
  unfold degree
  omega

def label (i : Fin (S.degree+1)) : TimeSlot := S.cuts.getD i.val (.test false)

lemma list_chain (T : TimeSlot → Operators Ambient)
    (k : ℕ) (l : List TimeSlot) (he : l.length = k+1) :
    (l.map T).prod = chain T T k (fun i => l.getD i.val (.test false)) := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at he
    | cons a l =>
      have hl : l = [] := List.length_eq_zero_iff.mp (by simpa using he)
      subst l
      simp [chain]
  | succ k ih =>
    cases l with
    | nil => simp at he
    | cons a l =>
      rw [List.map_cons,List.prod_cons,ih l (by simpa using he),chain]
      have htail : Fin.tail (fun i : Fin (k+1+1) => (a::l).getD i.val (.test false)) =
          (fun i : Fin (k+1) => l.getD i.val (.test false)) := by
        ext1 i
        simp [Fin.tail,List.getD]
      rw [htail]
      rfl

lemma propagate_eq (f : TimeSlot → OperatorFamily) (M : Operators Ambient)
    (K : Body) (h : ℝ) :
    propagate f M S.cuts K h =
      chain (fun a => f a K h * M) (fun a => f a K h * M) S.degree S.label :=
  list_chain _ _ _ S.length_eq

end Schedule
end Polygon.Hexagon.Packet.Spectral.Window

