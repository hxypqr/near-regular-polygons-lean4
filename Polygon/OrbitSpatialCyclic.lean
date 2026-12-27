import Polygon.OrbitSpatialPack

/-! # The schedule is independent of the time, moving polygon and spectral bands -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail
variable {n : ℕ} {ι : Type}

def cutsValid (w : Fin (n+1) → Bool) :=
  (w 0 = true → w (Fin.last n) ≠ true) ∧
  ∀ i : Fin n, w i.succ = true → w i.castSucc ≠ true

theorem cyclic_schedule {w : Fin (n+1) → Bool} (h : cutsValid w) (hn : 4 ≤ n) :
    ∃ A : Schedule (n+1), ∀ D C M : Operators Ambient,
      (∀ i j, ∃ B, Square (link D M i * link D M j) B) →
      ∀ {ι : Type} (b : HilbertBasis ι ℂ Ambient),
      spatialTrace b (chain (link D M) (link C M) n w) =
        spatialTrace b (interpret D C M A.cuts) := by
  cases he : w (Fin.last n) with
  | false =>
    have hf : finish w = 1 := by simp [finish,he]
    have hv : legalCuts .empty w := ⟨fun _ => rfl,h.2⟩
    obtain ⟨l,h₁,h₂,h₃⟩ := packed hv (by simp [Hold.tests,hf])
    refine ⟨⟨l,by simpa [Hold.width,hf] using h₁,
      by simpa [Hold.tests,hf] using h₂⟩,?_⟩
    intro D C M _ ι b
    change _ = spatialTrace b (interpret D C M l)
    rw [chain_end,h₃]
    simp [link,he,Hold.apply]
  | true =>
    have hf : finish w = 0 := by simp [finish,he]
    have hv : legalCuts .final w := ⟨fun h₀ => (h.1 h₀ he).elim,h.2⟩
    obtain ⟨l,h₁,h₂,h₃⟩ := packed hv (by simp [Hold.tests,hf])
    refine ⟨⟨l,by simpa [Hold.width,hf,Nat.add_comm] using h₁,
      by simpa [Hold.tests,hf] using h₂⟩,?_⟩
    intro D C M hsq ι b
    change _ = spatialTrace b (interpret D C M l)
    rw [chain_end,initial_rotate hn hsq,h₃]
    simp [link,he,Hold.apply]

end Polygon.Hexagon.Packet.Spectral.Window
