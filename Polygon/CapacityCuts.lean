import Polygon.CapacityHinge
import Polygon.CapacitySectorData

/-! Coupling the convex-density classification to the projected
eigenvalue response and the sector estimates. -/
noncomputable section
namespace Polygon.Capacity
open Clusters MeasureTheory Set

variable {n : ℕ} {R : Body} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Atlas n R E} {g : ℕ → Boundary R → ℝ} {s : Boundary R → ℝ} {q : ℝ → ℝ}
    {A B : Measure (Boundary R) → Prop}

theorem PDEInputs.mono (h : PDEInputs U g A) (hab : ∀ μ, A μ → B μ) : PDEInputs U g B := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,ha,hsec⟩ :=
    h K hK hp
  exact ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,cH,cV,sV,hΩ,cΩ,mΩ,bΩ,hW,iW,S,D,f,b,hb,hr,hM,hoff,
    fun e φ μ hφ hw hs => hab _ (ha e φ μ hφ hw hs),hsec⟩

theorem PDEInputs.hinge (h : PDEInputs U g (ConvexCut s q))
    (hq : ContinuousOn q (Icc 0 (1/2))) : PDEInputs U g (HingeCut s q) :=
  h.mono (fun _ hμ => hμ.hinge hq)

theorem DiskInputs.hinge (h : DiskInputs U g (ConvexCut s q))
    (hq : ContinuousOn q (Icc 0 (1/2))) : DiskInputs U g (HingeCut s q) := by
  intro K hK hp
  obtain ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,hΩ,cΩ,mΩ,bΩ,hW,iW,P,C,D,f,b,hb,hr,hM,hoff,ha⟩ := h K hK hp
  exact ⟨ψ,hψ,H,V,Ω,W,hH,iH,hV,iV,hΩ,cΩ,mΩ,bΩ,hW,iW,P,C,D,f,b,hb,hr,hM,hoff,
    fun e φ μ hφ hw hs => (ha e φ μ hφ hw hs).hinge hq⟩

theorem RotatedInputs.hinge (h : RotatedInputs U g (ConvexCut s q))
    (hq : ContinuousOn q (Icc 0 (1/2))) : RotatedInputs U g (HingeCut s q) := by
  intro K hK hp
  obtain ⟨φ,μ,hφ,hμ,ha,hrest⟩ := h K hK hp
  exact ⟨φ,μ,hφ,hμ,ha.hinge hq,hrest⟩

end Polygon.Capacity
