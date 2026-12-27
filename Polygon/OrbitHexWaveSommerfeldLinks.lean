import Polygon.OrbitHexWaveSommerfeldAssembly

/-! Cyclic admissibility of a finite operator word. The final factor
uses its own time and can have a different propagation range. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail

variable {α ι : Type} {T Z : α → Operators Ambient} {P Q : α → α → Prop}

def links (P Q : α → α → Prop) : (n : ℕ) → (Fin (n+1) → α) → Prop
  | 0,_ => True
  | 1,w => Q (w 0) (Fin.tail w 0)
  | n+2,w => P (w 0) (Fin.tail w 0) ∧ links P Q (n+1) (Fin.tail w)

def cyclic (P Q : α → α → Prop) (n : ℕ) (w : Fin (n+1) → α) :=
  links P Q n w ∧ P (w (Fin.last n)) (w 0)

lemma chain_links (hp : ∀ i j, T i * T j ≠ 0 → P i j)
    (hq : ∀ i j, T i * Z j ≠ 0 → Q i j)
    (n : ℕ) (w : Fin (n+1) → α) (h : chain T Z n w ≠ 0) :
    links P Q n w := by
  induction n with
  | zero => trivial
  | succ n ih =>
    rw [chain] at h
    cases n with
    | zero =>
      rw [chain] at h
      exact hq _ _ h
    | succ n =>
      refine ⟨hp _ _ ?_,ih _ (right_ne_zero_of_mul h)⟩
      rw [chain,← mul_assoc] at h
      exact left_ne_zero_of_mul h

lemma last_zero (n : ℕ) (w : Fin (n+1) → α) (U : Operators Ambient)
    (h : Z (w (Fin.last n)) * U = 0) : chain T Z n w * U = 0 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [chain,mul_assoc,ih (Fin.tail w) h,mul_zero]

theorem trace_cyclic {M : ℝ} (hs : ∀ i j, Square (T i * T j) M)
    (hp : ∀ i j, T i * T j ≠ 0 → P i j)
    (hq : ∀ i j, T i * Z j ≠ 0 → Q i j)
    (hz : ∀ i j, Z i * T j ≠ 0 → P i j)
    (b : HilbertBasis ι ℂ Ambient) (n : ℕ) (w : Fin (n+4+1) → α)
    (hne : spatialTrace b (chain T Z (n+4) w) ≠ 0) :
    cyclic P Q (n+4) w := by
  have hzero : spatialTrace b 0 = 0 := by simp [spatialTrace]
  refine ⟨chain_links hp hq _ _ (fun h => hne ((congrArg (spatialTrace b) h).trans hzero)),hz _ _ ?_⟩
  intro hz'
  apply hne
  let r := Fin.tail (Fin.tail w)
  let j := Fin.tail w 0
  let k := r 0
  let l := Fin.tail r 0
  let S := chain T Z n (Fin.tail (Fin.tail r))
  have he : chain T Z (n+4) w = (T (w 0) * T j) * ((T k * T l) * S) := by
    rw [chain,chain,chain,chain]
    simp only [mul_assoc]
    rfl
  have hb : (T k * T l) * S = chain T Z (n+2) r := by
    rw [chain,chain,mul_assoc]
  rw [he,(hs _ _).exchange ((hs _ _).right S) b b,hb,← mul_assoc,
    last_zero (n+2) r (T (w 0)) hz',zero_mul,hzero]

end Polygon.Hexagon.Packet.Spectral.Window

