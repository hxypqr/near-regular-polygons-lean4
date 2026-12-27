import Polygon.OrbitWordParamConeSlotMixed

/-! # Uniform cost and measurability of physical and direct factors in a mixed word -/

noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors
open Real Set Filter Topology Tail.Fan OrbitMark OrbitFactor CornerRate Hexagon.Packet
open Cone Cone.Slab
open scoped ContDiff
variable {N : ℕ} [NeZero N] {K : Body} {x y : Plane} {i : Fin N} {T : ℝ} {z : space N}

open Spectral MeasureTheory

namespace Beam
variable {a b h p : ℝ} {L M : Beam N}


variable {ι : Type} [DecidableEq ι]

variable (L : ι → Beam N) (A : Finset ι)

variable (W : ι → Slab)

lemma mixed_meas (G : Tail.Fan.NormalData K z) (h : ℝ) (T : ι → ℝ) (l : ι → Image)
    (i : ι) :
    Measurable (fun a : (Plane × Plane) × ℝ => mixed L A W z h T l i a.1.1 a.1.2 a.2) := by
  by_cases he : i ∈ A
  · simp only [mixed,if_pos he]
    exact (L i).signed_meas _ _ _ _ _
  simp only [mixed,if_neg he,actual_eq]
  exact (W i).physical_meas (G.gap _) ((center_cont z _).measurable.comp measurable_fst.fst)
    ((center_cont z _).measurable.comp measurable_fst.snd) measurable_snd h _

lemma mixed_cost (i : ι) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ {z : space N} {K : Body}, Tail.Fan.NormalData K z →
      Tail.Fan.delta z (L i).edge ≤ π/2 → ∀ (h : ℝ) (T : ι → ℝ) (l : ι → Image),
      ∀ (x y : Plane) (q : ℝ), ‖mixed L A W z h T l i x y q‖ ≤ M*(1+|q/h|) := by
  by_cases he : i ∈ A
  · obtain ⟨M,hM,hm⟩ := signed_cost (N:=N) (W i)
    refine ⟨M,hM,fun {z K} _ _ h T l x y q => ?_⟩
    rw [mixed,if_pos he]
    exact hm _ _ _ _ _ _ _ _
  obtain ⟨M,hM,hm⟩ := (W i).universal (a:=π/2) (by positivity)
  refine ⟨M,hM,fun {z K} G hv h T l x y q => ?_⟩
  rw [mixed,if_neg he,actual_eq]
  exact hm _ (G.gap _) (by linarith) _ _ _ _ _

end Beam

end Polygon.Transfer.NormalForm.Sectors
