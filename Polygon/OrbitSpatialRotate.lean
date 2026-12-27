import Polygon.OrbitHexWaveSommerfeldAssembly

/-! # Move a final factor across a trace using two square-integrable blocks -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail
variable {α ι : Type} {A B Z : Operators Ambient} {M N : ℝ}

theorem rotate_end (hA : Square A M) (hB : Square B N)
    (Z : Operators Ambient) (b : HilbertBasis ι ℂ Ambient) :
    spatialTrace b (A * B * Z) = spatialTrace b (Z * (A * B)) := by
  rw [mul_assoc,hA.exchange (hB.right Z) b b,mul_assoc,hB.exchange (hA.left Z) b b,mul_assoc]

def initial (T : α → Operators Ambient) : (n : ℕ) → (Fin (n+1) → α) → Operators Ambient
  | 0, _ => 1
  | n+1,w => T (w 0) * initial T n (Fin.tail w)

lemma chain_end (T Z : α → Operators Ambient) (n : ℕ) (w : Fin (n+1) → α) :
    chain T Z n w = initial T n w * Z (w (Fin.last n)) := by
  induction n with
  | zero => rw [initial,one_mul]; rfl
  | succ n ih =>
    rw [chain,initial,ih,mul_assoc]
    rfl

theorem initial_rotate {T : α → Operators Ambient} {n : ℕ} (hn : 4 ≤ n)
    (H : ∀ i j, ∃ M, Square (T i * T j) M)
    (w : Fin (n+1) → α) (Z : Operators Ambient) (b : HilbertBasis ι ℂ Ambient) :
    spatialTrace b (initial T n w * Z) = spatialTrace b (Z * initial T n w) := by
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm] at hm
  subst n
  let v := Fin.tail (Fin.tail w)
  let B := initial T m (Fin.tail (Fin.tail v))
  have he : initial T (m+4) w =
      (T (w 0) * T (Fin.tail w 0)) * ((T (v 0) * T (Fin.tail v 0)) * B) := by
    simp only [initial,mul_assoc]
    rfl
  obtain ⟨_,ha⟩ := H (w 0) (Fin.tail w 0)
  obtain ⟨_,hb⟩ := H (v 0) (Fin.tail v 0)
  rw [he,rotate_end ha (hb.right B)]

end Polygon.Hexagon.Packet.Spectral.Window
