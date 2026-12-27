import Polygon.OrbitGramLinear
import Polygon.OrbitGramFibre

/-! # Uniform finite jet bounds after integration over both free coordinates -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Longitudinal
open Real Set Filter Topology MeasureTheory Hexagon.Packet
open scoped ContDiff
variable {k : ℕ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem marginal_jets {P U : Set X} {K : Set (Variables k)} (hP : IsCompact P)
    (hu : IsOpen U) (hp : P ⊆ U) (hK : IsCompact K) (a : X → Variables k → ℂ)
    (ha : ∀ x ∈ U, ∀ v, ContDiffAt ℝ ∞ (Function.uncurry a) (x,v))
    (hs : ∀ x ∈ U, tsupport (a x) ⊆ K) :
    ∃ R M : ℝ, ∀ x ∈ P, Jet R M (marginal (a x)) := by
  obtain ⟨e,he⟩ := coordinates_linear k
  have hei : ⇑e.symm = (coordinates k).symm := by
    funext z
    apply (coordinates k).injective
    rw [MeasurableEquiv.apply_symm_apply,← he]
    exact e.apply_symm_apply _
  let A := Prod.fst '' (e '' K)
  let B := Prod.snd '' (e '' K)
  have hA : IsCompact A := (hK.image e.continuous).image continuous_fst
  have hB : IsCompact B := (hK.image e.continuous).image continuous_snd
  obtain ⟨R,hR⟩ := hB.isBounded.subset_closedBall 0
  let f := fun w : X × V k => fun r : ℝ × ℝ => a w.1 (e.symm (r,w.2))
  have hne {x} (hx : x ∈ U) (v : V k) (r : ℝ × ℝ) (hr : f (x,v) r ≠ 0) :
      r ∈ A ∧ v ∈ B := by
    have hw : (r,v) ∈ e '' K := ⟨_,hs _ hx (subset_tsupport _ hr),e.apply_symm_apply _⟩
    exact ⟨⟨_,hw,rfl⟩,⟨_,hw,rfl⟩⟩
  have heq {x} (hx : x ∈ U) (v) : marginal (a x) v = ∫ r in A, f (x,v) r := by
    rw [marginal,← hei]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (s:=A) (f:=f (x,v))
      (fun r hr => not_ne_iff.mp fun h => hr (hne hx v r h).1)).symm
  have ho := hu.prod (isOpen_univ (X:=V k))
  have ht : ContDiffOn ℝ ∞ (fun w => ∫ r in A, f w r) (U ×ˢ (univ : Set (V k))) := by
    refine Fibre.smooth_integral hA ho ?_
    intro z hz
    exact (ha _ hz.1.1 _).comp z
      (show ContDiffAt ℝ ∞ (fun w : (X × V k) × (ℝ × ℝ) =>
        (w.1.1,e.symm (w.2,w.1.2))) z by fun_prop)
  refine ⟨R,compact_jets hP R (fun x => marginal (a x)) ?_ ?_⟩
  · intro x hx v
    have hw := ho.mem_nhds (show (x,v) ∈ U ×ˢ univ from ⟨hp hx,mem_univ _⟩)
    refine (ht.contDiffAt hw).congr_of_eventuallyEq ?_
    filter_upwards [hw] with w hw'
    exact heq hw'.1 w.2
  · intro x hx
    refine Subset.trans (closure_minimal ?_ hB.isClosed) hR
    intro v hv
    by_contra h
    apply hv
    rw [heq (hp hx)]
    exact integral_eq_zero_of_ae (Eventually.of_forall fun r => not_ne_iff.mp
      fun hr => h (hne (hp hx) v r hr).2)

end Polygon.Transfer.NormalForm.Sectors.Longitudinal

