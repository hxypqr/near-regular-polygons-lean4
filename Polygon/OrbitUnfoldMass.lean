import Polygon.OrbitUnfoldInvariant

/-! # Recovering the full integral without assuming full-space integrability

Each physical summand is integrable by the short-time expansion. The
finite change of labels transfers this to all the reflected sectors. -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Unfold
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor CornerRate
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window Cone Cone.Slab
open Shear Shear.Billiard Wall
open scoped Classical ContDiff
variable {n : ℕ} [NeZero n] {K : Body} {z : space n} {L : Beam n} {i : Fin n}
    {x y : Plane} {e f : Bool} {a : Beam.Image}

open Coherent.Moving Metric
namespace Mass
variable {k : ℕ} {I : Type} {D : Finset I}
    {X : Fin (k+1) → Plane} {d : ℝ} {m : Fin (k+1) → Option (Fin n)}
    {f g : I → CycleSpace k → ℂ}

lemma global (hc : ∀ j, diskChart z K (X j) d (m j)) {a : CycleSpace k → ℂ}
    (hs : ∀ v, a v ≠ 0 → ∀ j, v.1 j ∈ ball (X j) d)
    (hi : ∀ U ∈ (Seam.seams m).powerset,
      Integrable ((Seam.physical K k).indicator (a ∘ Seam.reflect z m U))) : Integrable a := by
  let b := fun U => ((Seam.physical K k).indicator (a ∘ Seam.reflect z m U)) ∘ Seam.reflect z m U
  have hb (U) (hu : U ∈ (Seam.seams m).powerset) : Integrable (b U) :=
    ((Seam.preserving _).integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).mpr (hi U hu)
  apply (integrable_finsetSum _ hb).congr
  filter_upwards [Seam.off_wall K k] with v hv
  simp only [b,Function.comp_apply,Set.indicator,Seam.twice]
  by_cases he : a v = 0
  · simp [he]
  obtain ⟨ho,hu⟩ := Seam.unique hc (hs v he) hv
  rw [Finset.sum_eq_single_of_mem (Seam.outside K v) ho,if_pos ((hu _ ho).mpr rfl)]
  intro U hU hn
  exact if_neg (fun h => hn ((hu _ hU).mp h).symm)

theorem transfer (hc : ∀ j, diskChart z K (X j) d (m j))
    (hs : ∀ l ∈ D, ∀ v, f l v ≠ 0 → ∀ j, v.1 j ∈ ball (X j) d)
    (hi : ∀ l ∈ D, Integrable (g l))
    (he : ∀ U ∈ (Seam.seams m).powerset, ∃ p : I → I,
      Set.BijOn p D D ∧ ∀ l ∈ D,
        (Seam.physical K k).indicator (f (p l) ∘ Seam.reflect z m U) = g l) :
    (∑ l ∈ D, ∫ v, f l v) =
      (↑(Seam.seams m).powerset.card : ℂ) * ∑ l ∈ D, ∫ v, g l v := by
  have h (l) (hl : l ∈ D) : Integrable (f l) := by
    apply global hc (hs _ hl)
    intro U hU
    obtain ⟨p,hp,heq⟩ := he U hU
    obtain ⟨l',hl',rfl⟩ := hp.surjOn hl
    rw [heq _ hl']
    exact hi _ hl'
  calc
    _ = ∑ U ∈ (Seam.seams m).powerset, ∑ l ∈ D,
        ∫ v in Seam.physical K k, f l (Seam.reflect z m U v) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l hl => (Seam.full_disk hc (h l hl) (hs l hl)).symm
    _ = ∑ _ ∈ (Seam.seams m).powerset, ∑ l ∈ D, ∫ v, g l v := by
      refine Finset.sum_congr rfl fun U hU => ?_
      obtain ⟨p,hp,heq⟩ := he U hU
      symm
      refine Finset.sum_nbij p hp.mapsTo hp.injOn hp.surjOn ?_
      intro l hl
      rw [← heq l hl,integral_indicator Seam.measurable_physical]
      rfl
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
end Mass

end Polygon.Transfer.NormalForm.Sectors.Unfold
