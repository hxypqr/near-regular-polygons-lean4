import Polygon.OrbitSpatialRotate

/-! # A time schedule recording single and double intervals and the special band -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail

inductive Hold | empty | wide | final
inductive TimeSlot
  | ordinary (prior : Hold)
  | test (doubled : Bool)

namespace Hold
def width : Hold → ℕ
  | .empty => 0
  | _ => 1
def tests : Hold → ℕ
  | .final => 1
  | _ => 0
def apply (D C : Operators Ambient) : Hold → Operators Ambient
  | .empty => 1
  | .wide => D
  | .final => C
end Hold

namespace TimeSlot
def width : TimeSlot → ℕ
  | .ordinary p => p.width+1
  | .test b => if b then 2 else 1
def tests : TimeSlot → ℕ
  | .ordinary p => p.tests
  | .test _ => 1

def wave (D C : Operators Ambient) : TimeSlot → Operators Ambient
  | .ordinary p => p.apply D C * D
  | .test b => if b then D*C else C
end TimeSlot

structure Schedule (n : ℕ) where
  cuts : List TimeSlot
  duration : (cuts.map TimeSlot.width).sum = n
  unique : (cuts.map TimeSlot.tests).sum = 1

def interpret (D C M : Operators Ambient) (l : List TimeSlot) :=
  (l.map (fun a => a.wave D C * M)).prod

def link (D M : Operators Ambient) (erase : Bool) := D * (if erase then 1 else M)

def legalCuts (p : Hold) {n : ℕ} (w : Fin (n+1) → Bool) :=
  (w 0 = true → p = .empty) ∧
    ∀ i : Fin n, w i.succ = true → w i.castSucc ≠ true

lemma legal_tail {n : ℕ} {p : Hold} {w : Fin (n+1+1) → Bool}
    (H : legalCuts p w) : legalCuts (if w 0 then .wide else .empty) (Fin.tail w) := by
  refine ⟨fun h => if_neg (H.2 0 h),fun i => H.2 i.succ⟩

lemma width_bounds (s : TimeSlot) : 1 ≤ s.width ∧ s.width ≤ 2 := by
  cases s with
  | ordinary p => cases p <;> decide
  | test b => cases b <;> decide

end Polygon.Hexagon.Packet.Spectral.Window
