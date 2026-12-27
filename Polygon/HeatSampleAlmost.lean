import Polygon.HeatConeDrop
import Polygon.HeatAlmostTime
import Polygon.HeatWitness
import Polygon.HeatShift

/-! # Almost every tuple separates limiting polygon secants

At each step the analytic observation avoids a finite exceptional
set of annihilators almost everywhere. Slice the cone by its kernel
and integrate over the remaining times using the product measure.
At the last step polynomial dependence excludes a unit witness. -/
noncomputable section
namespace Polygon.HeatSample
open Filter Topology MeasureTheory Set OrbitFactor

theorem ae_good {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {a : ℝ → E →L[ℝ] ℝ}
    (ha : ∀ t, 0 < t → AnalyticAt ℝ a t)
    (hs : Submodule.span ℝ (a '' Set.Ioi 0) = ⊤) {S : Set E}
    (hc : IsClosed S) (hS : ∀ v ∈ S, ∀ c : ℝ, 0 < c → c • v ∈ S)
    (h : Thin S (d+1)) : ∀ᵐ t : Fin d → ℝ ∂volume, Good S a t := by
  induction d generalizing S with
  | zero =>
    exact Eventually.of_forall fun _ _ v hv hu _ => h.no_unit hS v hv hu
  | succ d ih =>
    obtain ⟨B,hB,hb⟩ := h.drop (Nat.succ_pos d)
    apply ae_cons (measurable_good hc ha (d+1))
    filter_upwards [avoid ha hs B hB] with s hs'
    by_cases hp : 0 < s
    · let T := {v | v ∈ S ∧ a s v = 0}
      have hT : IsClosed T := hc.inter (isClosed_eq (a s).continuous continuous_const)
      have he : ∀ v ∈ T, ∀ c : ℝ, 0 < c → c • v ∈ T := by
        intro v hv c hd
        exact ⟨hS v hv.1 c hd,by rw [map_smul,hv.2,smul_zero]⟩
      filter_upwards [ih hT he (hb (a s) (hs' hp))] with t ht hpos v hv hu hz
      exact ht (fun i => by simpa using hpos i.succ) v
        ⟨hv,by simpa using hz 0⟩ hu (fun i => by simpa using hz i.succ)
    · exact Eventually.of_forall fun t hpos => (hp (by simpa using hpos 0)).elim

private theorem blow_cone {V E : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] (f : V → E) :
    ∀ v ∈ closure (Blow f), ∀ c : ℝ, 0 < c → c • v ∈ closure (Blow f) := by
  intro v hv c hc
  have hs : Blow f ⊆ (fun x => c • x) ⁻¹' closure (Blow f) := by
    rintro z ⟨x,s,ht,hz⟩
    refine subset_closure (s:=Blow f) ⟨x,fun i => c * s i,ht.const_mul_atTop hc,?_⟩
    simpa only [smul_smul] using hz.const_smul c
  exact closure_minimal hs (isClosed_closure.preimage (continuous_id.const_smul c)) hv

theorem ae_secants {n : ℕ} [NeZero n] {ι : Type} [Fintype ι] (hn : 3 ≤ n)
    (A : Invariants n ι) {a : ℝ → Row ι} (ha : ∀ t, 0 < t → AnalyticAt ℝ a t)
    (hs : Submodule.span ℝ (a '' Set.Ioi 0) = ⊤) :
    ∀ᵐ t : Fin (4*n-7) → ℝ ∂volume, (∀ i, 0 < t i) → ∀ v, ‖v‖ = 1 →
      LimitDirection (coords A.p '' Metric.closedBall 0 (1/2)) v →
      (∀ i, a (t i) v = 0) → False := by
  obtain ⟨V,hV,hN,hD,f,hd,hf,hv⟩ := shifted hn A
  have ht := (blow_thin f hf).closure
  rw [hd] at ht
  filter_upwards [ae_good ha hs isClosed_closure (blow_cone f) ht] with t h hp v hu he
  exact h hp v (subset_closure (hv v he)) hu

end Polygon.HeatSample
