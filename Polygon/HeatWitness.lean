import Polygon.HeatParam

/-! # Unit witnesses for failure of separation

Polynomial dependence passes to closure. At dimension one it rules
out every nonzero positive ray. For a closed cone, compactness of the
unit section makes simultaneous detection open on the positive orthant.
No regularity of the observation curve at nonpositive times is needed. -/

noncomputable section
namespace Polygon.HeatSample
open Set Metric Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {a : ℝ → E →L[ℝ] ℝ} {d : ℕ}

def Good (S : Set E) (a : ℝ → E →L[ℝ] ℝ) (t : Fin d → ℝ) : Prop :=
  (∀ i, 0 < t i) → ∀ v ∈ S, ‖v‖ = 1 → (∀ i, a (t i) v = 0) → False

theorem Thin.closure (h : Thin S d) : Thin (closure S) d := by
  intro L
  obtain ⟨p,hp,hz⟩ := h L
  have hc : Continuous (fun v => MvPolynomial.eval (fun i => L i v) p) :=
    (MvPolynomial.continuous_eval p).comp (continuous_pi fun i => (L i).continuous)
  exact ⟨p,hp,fun _ hv => closure_minimal (fun v h => hz v h)
    (isClosed_eq hc (continuous_const (y:=(0:ℝ)))) hv⟩

theorem Thin.no_unit (h : Thin S 1)
    (hs : ∀ v ∈ S, ∀ c : ℝ, 0 < c → c • v ∈ S)
    (v : E) (hv : v ∈ S) (hu : ‖v‖ = 1) : False := by
  obtain ⟨L,_,hL⟩ := exists_dual_vector ℝ v (hu.trans_ne one_ne_zero)
  have he : L v = 1 := hL.trans hu
  obtain ⟨p,hp,hz⟩ := h (fun _ => L)
  apply hp
  refine MvPolynomial.funext_set (fun _ => Ioi 0) (fun _ => Ioi_infinite _) ?_
  intro x hx
  have hx' : 0 < x 0 := hx 0 (mem_univ _)
  have hf : (fun _ : Fin 1 => L (x 0 • v)) = x := by
    funext i
    rw [map_smul,he,smul_eq_mul,mul_one,Subsingleton.elim i 0]
  rw [map_zero,← hf]
  exact hz _ (hs v hv _ hx')

private theorem open_witness (ha : ∀ t, 0 < t → AnalyticAt ℝ a t) (d : ℕ) :
    IsOpen {p : (Fin d → ℝ) × E | ∃ i, 0 < p.1 i ∧ a (p.1 i) p.2 ≠ 0} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro p ⟨i,hi,he⟩
  have ht : ContinuousAt (fun q : (Fin d → ℝ) × E => q.1 i) p :=
    ((continuous_apply i).comp continuous_fst).continuousAt
  have hf : ContinuousAt (fun q : (Fin d → ℝ) × E => a (q.1 i) q.2) p :=
    ((ha _ hi).continuousAt.comp (f:=fun q : (Fin d → ℝ) × E => q.1 i) ht).clm_apply
      continuous_snd.continuousAt
  filter_upwards [ht.eventually (lt_mem_nhds hi),hf.eventually (eventually_ne_nhds he)]
    with q hq hq'
  exact ⟨i,hq,hq'⟩

variable [FiniteDimensional ℝ E]

theorem measurable_good (hc : IsClosed S) (ha : ∀ t, 0 < t → AnalyticAt ℝ a t)
    (d : ℕ) : MeasurableSet {t : Fin d → ℝ | Good S a t} := by
  let K := S ∩ sphere (0:E) 1
  let U := {p : (Fin d → ℝ) × E | ∃ i, 0 < p.1 i ∧ a (p.1 i) p.2 ≠ 0}
  let V := {t : Fin d → ℝ | ∀ v ∈ K, (t,v) ∈ U}
  let P := {t : Fin d → ℝ | ∀ i, 0 < t i}
  have hK : IsCompact K := (isCompact_sphere _ _).inter_left hc
  have hV : IsOpen V := by
    refine isOpen_iff_mem_nhds.mpr fun t ht => ?_
    have hsub : {t} ×ˢ K ⊆ U := by
      rintro ⟨s,v⟩ ⟨hs,hv⟩
      obtain rfl : s = t := hs
      exact ht v hv
    obtain ⟨A,B,hA,_,h₁,h₂,h₃⟩ := generalized_tube_lemma isCompact_singleton hK
      (open_witness ha d) hsub
    exact mem_of_superset (hA.mem_nhds (h₁ (mem_singleton _)))
      (fun _ hs _ hv => h₃ ⟨hs,h₂ hv⟩)
  have hP : IsOpen P := by
    rw [show P = ⋂ i : Fin d, {t : Fin d → ℝ | 0 < t i} by ext; simp [P]]
    exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
  have he : {t : Fin d → ℝ | Good S a t} = Pᶜ ∪ V := by
    ext t
    constructor
    · intro ht
      by_cases hp : t ∈ P
      · right
        rintro v ⟨hv,hu⟩
        rw [mem_sphere,dist_zero_right] at hu
        by_contra h
        exact ht hp v hv hu (fun i => Classical.byContradiction fun hn => h ⟨i,hp i,hn⟩)
      · exact Or.inl hp
    · rintro (h|h) hp v hv hu hz
      · exact h hp
      · obtain ⟨i,_,hi⟩ := h v ⟨hv,by rw [mem_sphere,dist_zero_right];exact hu⟩
        exact hi (hz i)
  rw [he]
  exact hP.measurableSet.compl.union hV.measurableSet

end Polygon.HeatSample
