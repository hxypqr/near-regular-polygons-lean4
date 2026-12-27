import Polygon.HeatGermObservation
import Polygon.HeatGermBasis
import Polygon.HeatGermInverse

/-! # Generic analytic generation in the minimal number of heat samples -/
noncomputable section
namespace Polygon.HeatSample
open OrbitFactor OrbitMark Filter Topology Set MeasureTheory
variable {n : ℕ} [NeZero n] {R : Body} {ι : Type} [Fintype ι] {m : ℕ}

theorem ae_germs (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    (hm : Fintype.card ι = m) :
    ∀ᵐ t : Fin m → ℝ ∂volume, Function.Injective t ∧
      ((∀ i, 0 < t i) → GeneratesGerms (observations hn hR t)) := by
  filter_upwards [ae_full_basis hn hR A gen hm] with t ht
  refine ⟨ht.1,fun hp => ⟨observations_analytic hn hR hp,
    fun g => Eventually.of_forall (observations_invariant hn hR t g),?_⟩⟩
  intro f hf hi
  obtain ⟨F,hF,hd,he⟩ := heat_factor hn hR A hp
  obtain ⟨G,hG,hg⟩ := factor (V:=↥(space n)) (G:=DihedralGroup n)
    A.generates A.invariant hf hi
  obtain ⟨ψ,hψ,hp'⟩ := germ_comp hm F hF (ht.2 hp F hd) G hG
  have hz := he.self_of_nhds
  rw [coords_zero] at hz
  rw [← hz] at hψ
  have hc := (coords_continuous A.generates.1).tendsto 0
  rw [coords_zero] at hc
  refine ⟨ψ ∘ normalizeTimes t,hψ.comp (normalizeTimes_analytic t _),?_⟩
  filter_upwards [he,hg,hc.eventually hp'] with x hex hgx hpx
  rw [hgx,Function.comp_apply,hex,hpx]

omit [NeZero n] in
lemma open_tuples {I : Set ℝ} (ho : IsOpen I) :
    IsOpen {t : Fin m → ℝ | ∀ i, t i ∈ I} := by
  rw [setOf_forall]
  exact isOpen_iInter_of_finite fun i => ho.preimage (continuous_apply i)

/-- The full-measure statement specializes to every open set of positive times. -/
theorem ae_germs_on (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    (hm : Fintype.card ι = m) (I : Set ℝ) (ho : IsOpen I) (hp : I ⊆ Ioi 0) :
    ∀ᵐ t : Fin m → ℝ ∂volume.restrict {t : Fin m → ℝ | ∀ i, t i ∈ I},
      Function.Injective t ∧ GeneratesGerms (observations hn hR t) := by
  have hs : MeasurableSet {t : Fin m → ℝ | ∀ i, t i ∈ I} :=
    (open_tuples ho).measurableSet
  refine (ae_restrict_iff' hs).mpr ?_
  filter_upwards [ae_germs hn hR A gen hm] with t ht hI
  exact ⟨ht.1,ht.2 fun i => hp (hI i)⟩

theorem exists_germs_on (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    (gen : Generation ((Tail.marked_estimates hn hR).marked.fullRow A) n)
    (hm : Fintype.card ι = m) (I : Set ℝ) (ho : IsOpen I) (hp : I ⊆ Ioi 0)
    (hne : I.Nonempty) :
    ∃ t : Fin m → ℝ, (∀ i, t i ∈ I) ∧ Function.Injective t ∧
      GeneratesGerms (observations hn hR t) := by
  obtain ⟨a,ha⟩ := hne
  exact Measure.exists_mem_of_measure_ne_zero_of_ae
    ((open_tuples ho).measure_pos volume ⟨fun _ => a,fun _ => ha⟩).ne'
    (ae_germs_on hn hR A gen hm I ho hp)

end Polygon.HeatSample
