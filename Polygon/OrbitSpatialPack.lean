import Polygon.OrbitSpatialSchedule

/-! # Consecutive propagation factors can be grouped independently of all their values -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail
variable {n : ℕ}

def finish (w : Fin (n+1) → Bool) : ℕ := if w (Fin.last n) then 0 else 1

def Packed (p : Hold) (w : Fin (n+1) → Bool) (l : List TimeSlot) :=
  (l.map TimeSlot.width).sum = p.width + n + finish w ∧
  (l.map TimeSlot.tests).sum = p.tests + finish w ∧
  ∀ D C M : Operators Ambient, interpret D C M l =
    p.apply D C * initial (link D M) n w *
      (if w (Fin.last n) then 1 else C * M)

theorem packed {p : Hold} {w : Fin (n+1) → Bool} (H : legalCuts p w)
    (hp : p.tests + finish w ≤ 1) : ∃ l, Packed p w l := by
  induction n generalizing p with
  | zero =>
    have hl : Fin.last 0 = 0 := rfl
    unfold finish at hp
    rw [hl] at hp
    cases he : w 0 with
    | true =>
      have ha := H.1 he
      subst p
      refine ⟨[],?_⟩
      simp [Packed,finish,hl,he,interpret,Hold.width,Hold.tests,Hold.apply,initial]
    | false =>
      cases p with
      | empty =>
        refine ⟨[.test false],?_⟩
        simp [Packed,finish,hl,he,interpret,TimeSlot.width,TimeSlot.tests,
          TimeSlot.wave,Hold.width,Hold.tests,Hold.apply,initial]
      | wide =>
        refine ⟨[.test true],?_⟩
        simp [Packed,finish,hl,he,interpret,TimeSlot.width,TimeSlot.tests,
          TimeSlot.wave,Hold.width,Hold.tests,Hold.apply,initial,mul_assoc]
      | final => simp [Hold.tests,he] at hp
  | succ n ih =>
    have ht : finish (Fin.tail w) = finish w := rfl
    have hl : Fin.tail w (Fin.last n) = w (Fin.last (n+1)) := rfl
    have hv := legal_tail H
    have hb : finish (Fin.tail w) ≤ 1 := by omega
    cases he : w 0 with
    | true =>
      have ha := H.1 he
      subst p
      simp only [he,if_true] at hv
      obtain ⟨l,h₁,h₂,h₃⟩ := ih hv (by simpa [Hold.tests] using hb)
      refine ⟨l,?_,?_,?_⟩
      · rw [h₁,ht]; simp [Hold.width,Nat.add_comm]
      · rw [h₂,ht]; rfl
      · intro D C M
        rw [h₃ D C M,initial,hl]
        simp [Hold.apply,link,he]
    | false =>
      simp only [he,Bool.false_eq_true,if_false] at hv
      obtain ⟨l,h₁,h₂,h₃⟩ := ih hv (by simpa [Hold.tests] using hb)
      refine ⟨.ordinary p :: l,?_,?_,?_⟩
      · simp only [List.map_cons,List.sum_cons,TimeSlot.width,h₁,Hold.width,ht]
        omega
      · simp [TimeSlot.tests,h₂,Hold.tests,ht]
      · intro D C M
        change p.apply D C * D * M * interpret D C M l = _
        rw [h₃ D C M,initial,hl]
        simp [Hold.apply,link,he,mul_assoc]

end Polygon.Hexagon.Packet.Spectral.Window
