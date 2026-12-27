import Polygon.OrbitSpatialSupportMask
import Polygon.OrbitSpatialAngularIntegral

/-! # Support projection preserves the realization by a controlled spatial kernel -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Angular
open Real Filter Topology MeasureTheory Set Tail Tail.Fan OrbitMark OrbitFactor
open Hexagon.Packet Hexagon.Packet.Spectral Hexagon.Packet.Spectral.Window
open scoped InnerProductSpace

variable {ι : Type} {M R h : ℝ} {m : ℕ} {A B : Op} {u : List Op}

variable {N : ℕ}

theorem IntegralOp.restrict (L : Layout N) (i : Fin L.count) (ha : IntegralOp A) :
    IntegralOp ((L.supportMask i).multiplier * A) := by
  obtain ⟨k,⟨hm,g,f,hg,hf,hk⟩,ht⟩ := ha
  let l : SpatialKernel := fun x y => (L.supportMask i).f x * k x y
  have hu : Measurable (L.supportMask i).f :=
    measurable_const.indicator (isClosed_tsupport _).measurableSet
  refine ⟨l,⟨(hu.comp measurable_fst).mul hm,g,f,hg,hf,?_⟩,?_⟩
  · intro x y
    have hx : ‖(L.supportMask i).f x‖ ≤ 1 := by
      by_cases h : x ∈ L.supports i <;> simp [Layout.supportMask,h]
    unfold l
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hx).trans (hk x y)
  intro v
  change ∀ᵐ x ∂volume, (L.supportMask i).clip (A v) x = _
  filter_upwards [(L.supportMask i).clip_ae (A v),ht v] with x hx h
  simp only [l,hx,h,mul_assoc,integral_const_mul]

theorem IntegralOp.exchange (b : HilbertBasis ι ℂ Ambient)
    (ha : IntegralOp A) (hb : IntegralOp B) :
    spatialTrace b (A*B) = spatialTrace b (B*A) := by
  obtain ⟨k,hk,ha⟩ := ha
  obtain ⟨l,hl,hb⟩ := hb
  rw [spatialTrace,spatialTrace,(Acts.trace hk hl ha hb b).tsum_eq,
    (Acts.trace hl hk hb ha b).tsum_eq,hk.swap hl]

end Polygon.Transfer.NormalForm.Sectors.Angular

