import Polygon.CapacityPDE
import Polygon.SectorUniform
import Polygon.Scaling

/-! The spectral and geometric conclusions of the cut model. -/
noncomputable section
namespace Polygon.Capacity
open Clusters MeasureTheory

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ} {A : Measure (Boundary R) → Prop}

theorem PDEInputs.rotated (h : PDEInputs U g A) : RotatedInputs U g A :=
  h.disk.rotated (fun h => Selection.spectral_continuity scaled_inclusion h)

theorem PDEInputs.sectorData (h : PDEInputs U g A) (hn : 3 ≤ n) :
    ∀ α : ℝ, 0 < α → α < ((n:ℝ)-2)/(2*n) → SectorData U (1/α) := by
  intro α hα ha K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,_,_,_,_,_,_,_,_,hsector⟩ :=
    h K hK hp
  have hn' : (2:ℝ) < n := by exact_mod_cast (show 2 < n by omega)
  have hp' : 0 < (n:ℝ)-2 := by linarith
  have hν : 0 < (n:ℝ)/(n-2:ℝ) := by positivity
  refine ⟨ψ,hψ,H,V,hH,iH,hV,iV,S.pair,⟨S.data⟩,hsector.sectors hν ?_⟩
  rw [← mul_div_assoc,div_lt_div_iff₀ hp' hα]
  rw [lt_div_iff₀ (by positivity)] at ha
  linarith

end Polygon.Capacity
