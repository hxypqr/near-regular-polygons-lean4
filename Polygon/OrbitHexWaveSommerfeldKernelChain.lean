import Polygon.OrbitHexWaveSommerfeldKernelTrace

/-! The closed product as an iterated integral. All spatial basis vectors
are eliminated, for arbitrary finite words and arbitrary polygon order. -/
noncomputable section
namespace Polygon.Hexagon.Packet.Spectral.Window
open Tail MeasureTheory Set Filter
open scoped InnerProductSpace

variable {α ι : Type} {T Z : α → Operators Ambient} {J K : α → SpatialKernel}

def thread (J K : α → SpatialKernel) : (n : ℕ) → (Fin (n+1) → α) → SpatialKernel
  | 0,w => K (w 0)
  | n+1,w => contract (J (w 0)) (thread J K n (Fin.tail w))

def loop (J K : α → SpatialKernel) (n : ℕ) (w : Fin (n+1) → α) : ℂ :=
  ∫ x, thread J K n w x x

def Kernels (T : α → Operators Ambient) (J : α → SpatialKernel) : Prop :=
  ∀ i, Controlled (J i) ∧ Acts (J i) (T i)

theorem Kernels.thread (hJ : Kernels T J) (hK : Kernels Z K)
    (n : ℕ) (w : Fin (n+1) → α) :
    Controlled (Window.thread J K n w) ∧
    Acts (Window.thread J K n w) (chain T Z n w) := by
  induction n with
  | zero => exact hK _
  | succ n ih =>
    obtain ⟨h₁,h₂⟩ := hJ (w 0)
    obtain ⟨h₃,h₄⟩ := ih (Fin.tail w)
    exact ⟨h₁.mul h₃,Acts.mul h₁ h₃ h₂ h₄⟩

theorem Kernels.hasSum (hJ : Kernels T J) (hK : Kernels Z K)
    (b : HilbertBasis ι ℂ Ambient) {n : ℕ} (hn : 1 ≤ n)
    (w : Fin (n+1) → α) :
    HasSum (fun i => ⟪b i,chain T Z n w (b i)⟫_ℂ) (loop J K n w) := by
  cases n with
  | zero => omega
  | succ n =>
    obtain ⟨h₁,h₂⟩ := hJ (w 0)
    obtain ⟨h₃,h₄⟩ := hJ.thread hK n (Fin.tail w)
    exact Acts.trace h₁ h₃ h₂ h₄ b

theorem Kernels.trace (hJ : Kernels T J) (hK : Kernels Z K)
    (b : HilbertBasis ι ℂ Ambient) {n : ℕ} (hn : 1 ≤ n)
    (w : Fin (n+1) → α) :
    spatialTrace b (chain T Z n w) = loop J K n w :=
  (hJ.hasSum hK b hn w).tsum_eq

end Polygon.Hexagon.Packet.Spectral.Window
