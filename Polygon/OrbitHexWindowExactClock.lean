import Polygon.OrbitHexWindowExactSample

/-! # The schedule operator retains the unerased sites in their original order

The accumulated widths recover the original site index. The offset is
one when the final erased step is rotated to the start of the trace. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail
variable {n : ℕ}

def tick (l : List TimeSlot) (i : ℕ) := ((l.take (i+1)).map TimeSlot.width).sum

def Registers (p : Hold) (w : Fin (n+1) → Bool) (l : List TimeSlot) : Prop :=
  ∀ u : ℕ, (∃ i, i < l.length ∧ u = tick l i) ↔
    ∃ j : Fin (n+1), w j = false ∧ u = j.val + 1 + p.width

lemma Registers.omit {w : Fin (n+1+1) → Bool} {l : List TimeSlot}
    (h : Registers .wide (Fin.tail w) l) (he : w 0 = true) :
    Registers .empty w l := by
  intro u
  rw [h u]
  constructor
  · rintro ⟨j,hj,rfl⟩
    exact ⟨j.succ,hj,by simp [Hold.width]⟩
  rintro ⟨j,hj,rfl⟩
  cases j using Fin.cases with
  | zero => simp [he] at hj
  | succ j => exact ⟨j,hj,by simp [Hold.width]⟩

lemma Registers.keep {w : Fin (n+1+1) → Bool} {l : List TimeSlot}
    (h : Registers .empty (Fin.tail w) l) (he : w 0 = false) (p : Hold) :
    Registers p w (.ordinary p :: l) := by
  have h₀ : tick (.ordinary p :: l) 0 = p.width+1 := by simp [tick,TimeSlot.width]
  have hs (i) : tick (.ordinary p :: l) (i+1) = p.width+1 + tick l i := by
    simp [tick,TimeSlot.width]
  intro u
  constructor
  · rintro ⟨i,hi,rfl⟩
    cases i with
    | zero => exact ⟨0,he,by simp [h₀,Nat.add_comm]⟩
    | succ i =>
      obtain ⟨j,hj,hu⟩ := (h (tick l i)).mp ⟨i,by simpa using hi,rfl⟩
      refine ⟨j.succ,hj,?_⟩
      rw [hs,hu]
      simp only [Hold.width,Fin.val_succ]
      omega
  rintro ⟨j,hj,rfl⟩
  cases j using Fin.cases with
  | zero => exact ⟨0,by simp,by simp [h₀,Nat.add_comm]⟩
  | succ j =>
    obtain ⟨i,hi,hu⟩ := (h _).mpr ⟨j,hj,rfl⟩
    refine ⟨i+1,by simpa using hi,?_⟩
    rw [hs,←hu]
    simp only [Hold.width,Fin.val_succ]
    omega

theorem registered {p : Hold} {w : Fin (n+1) → Bool} (H : legalCuts p w)
    (hp : p.tests + finish w ≤ 1) : ∃ l, Packed p w l ∧ Registers p w l := by
  induction n generalizing p with
  | zero =>
    have hl : Fin.last 0 = 0 := rfl
    unfold finish at hp
    rw [hl] at hp
    cases he : w 0 with
    | true =>
      have ha := H.1 he
      subst p
      refine ⟨[],?_,by simp [Registers,Fin.exists_fin_one,he]⟩
      simp [Packed,finish,hl,he,interpret,Hold.width,Hold.tests,Hold.apply,initial]
    | false =>
      cases p with
      | empty =>
        refine ⟨[.test false],?_,by simp [Registers,Fin.exists_fin_one,he,tick,Hold.width,TimeSlot.width]⟩
        simp [Packed,finish,hl,he,interpret,TimeSlot.width,TimeSlot.tests,
          TimeSlot.wave,Hold.width,Hold.tests,Hold.apply,initial]
      | wide =>
        refine ⟨[.test true],?_,by simp [Registers,Fin.exists_fin_one,he,tick,Hold.width,TimeSlot.width]⟩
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
      obtain ⟨l,⟨h₁,h₂,h₃⟩,hreg⟩ := ih hv (by simpa [Hold.tests] using hb)
      refine ⟨l,⟨?_,?_,?_⟩,hreg.omit he⟩
      · rw [h₁,ht]; simp [Hold.width,Nat.add_comm]
      · rw [h₂,ht]; rfl
      · intro D C M
        rw [h₃ D C M,initial,hl]
        simp [Hold.apply,link,he]
    | false =>
      simp only [he,Bool.false_eq_true,if_false] at hv
      obtain ⟨l,⟨h₁,h₂,h₃⟩,hreg⟩ := ih hv (by simpa [Hold.tests] using hb)
      refine ⟨.ordinary p :: l,⟨?_,?_,?_⟩,hreg.keep he p⟩
      · simp only [List.map_cons,List.sum_cons,TimeSlot.width,h₁,Hold.width,ht]
        omega
      · simp [TimeSlot.tests,h₂,Hold.tests,ht]
      · intro D C M
        change p.apply D C * D * M * interpret D C M l = _
        rw [h₃ D C M,initial,hl]
        simp [Hold.apply,link,he,mul_assoc]

end Polygon.Hexagon.Packet.Spectral.Window


