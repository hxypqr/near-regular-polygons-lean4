import Polygon.OrbitGramPatch
import Polygon.OrbitGramJet

/-! # Transport of a parameter family without edge terms at the chart boundary -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.CornerPlan
open Real Set Filter Topology Longitudinal
open scoped ContDiff Fin.CommRing
variable {n k : ℕ} [NeZero n] {R : Body} {X : Fin (k+1) → Plane}
    {e : Fin (k+1) → Fin n} {T : Fin (k+1) → ℝ} {G : CornerPlan e T X}
    {b u p : Samples k}


open MeasureTheory Hexagon.Packet
variable {E : Type} [MeasureSpace E] {F : Variables k ≃ᵐ E} {D : Longitudinal.Chart k E}
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {U P : Set W} {K : Set (Variables k)}

lemma smooth_volume {A : W → Variables k →L[ℝ] Variables k} {w : W}
    (hA : ContDiffAt ℝ ∞ A w) : ContDiffAt ℝ ∞ (fun t => (A t).det) w := by
  let b := Module.finBasis ℝ (Variables k)
  change ContDiffAt ℝ ∞ (fun t => LinearMap.det (A t).toLinearMap) w
  simp only [← LinearMap.det_toMatrix b,Matrix.det_apply',LinearMap.toMatrix_apply]
  apply ContDiffAt.sum
  intro σ _
  apply contDiffAt_const.mul
  apply contDiffAt_prod
  intro i _
  exact (b.coord (σ i)).toContinuousLinearMap.contDiff.contDiffAt.comp _
    (hA.clm_apply (contDiffAt_const (c:=b i)))

theorem Patch.transport (H : G.Patch b u p F D) (ho : IsOpen U) (hK : IsCompact K)
    (hk : K ⊆ D.g '' D.U) (a : W → E → ℂ)
    (ha : ∀ w ∈ U, ∀ v, ContDiffAt ℝ ∞ (fun z : W × Variables k => a z.1 (F z.2)) (w,v))
    (hs : ∀ w ∈ U, tsupport (a w ∘ F) ⊆ K) :
    ∃ L : Set (Variables k), IsCompact L ∧ L ⊆ D.U ∧
      ∀ w ∈ U, tsupport (D.density (a w)) ⊆ L ∧
        ∀ v, ContDiffAt ℝ ∞ (fun z : W × Variables k => D.density (a z.1) z.2) (w,v) := by
  obtain ⟨f,hf,hfg⟩ := H.forward
  have hc := hK.image_of_continuousOn (hf.mono hk)
  have hl : f '' K ⊆ D.U := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨v,hv,rfl⟩ := hk hx
    rwa [hfg v hv]
  have ht (w) (hw : w ∈ U) : tsupport (D.density (a w)) ⊆ f '' K := by
    refine closure_minimal ?_ hc.isClosed
    intro v hv
    change D.density (a w) v ≠ 0 at hv
    have hv' : v ∈ D.U := by
      by_contra he
      exact hv (indicator_of_notMem he _)
    refine ⟨D.g v,hs w hw (subset_tsupport _ ?_),hfg v hv'⟩
    intro he
    change a w (F (D.g v)) = 0 at he
    exact hv (by simp [Longitudinal.Chart.density,Longitudinal.Chart.push,H.frame_eq,hv',he])
  refine ⟨_,hc,hl,fun w hw => ⟨ht w hw,fun v => ?_⟩⟩
  by_cases hv : v ∈ D.U
  · have hg : ContDiffAt ℝ ∞ D.g v := (H.analytic v hv).of_le (by simp)
    have hd : ContDiffAt ℝ ∞ (fun y => (fderiv ℝ D.g y).det) v :=
      smooth_volume (hg.fderiv_right (by simp))
    have hm : ContDiffAt ℝ ∞ (fun z : W × Variables k => (z.1,D.g z.2)) (w,v) :=
      contDiffAt_fst.prodMk (hg.comp _ contDiffAt_snd)
    have ha' := (ha w hw (D.g v)).comp (w,v) hm
    refine (((hd.abs (H.nonzero _ hv)).comp (w,v) contDiffAt_snd).smul ha').congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_snd.eventually (H.isOpen.mem_nhds hv)] with z hz
    simp only [Longitudinal.Chart.density,Longitudinal.Chart.push,H.frame_eq,indicator_of_mem hz]
    rfl
  · have hv' : v ∈ (f '' K)ᶜ := fun h => hv (hl h)
    refine (contDiffAt_const (c:=(0:ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hw),
      continuousAt_snd.eventually (hc.isClosed.isOpen_compl.mem_nhds hv')] with z hz hz'
    exact not_ne_iff.mp fun h => hz' (ht z.1 hz (subset_tsupport _ h))

variable [FiniteDimensional ℝ W]

theorem Patch.estimates (H : G.Patch b u p F D) (hP : IsCompact P) (ho : IsOpen U)
    (hU : P ⊆ U) (hK : IsCompact K) (hk : K ⊆ D.g '' D.U) (a : W → E → ℂ)
    (ha : ∀ w ∈ U, ∀ v, ContDiffAt ℝ ∞ (fun z : W × Variables k => a z.1 (F z.2)) (w,v))
    (hs : ∀ w ∈ U, tsupport (a w ∘ F) ⊆ K) :
    ∃ R M : ℝ, ∀ w ∈ P, D.Covers (a w) ∧ Integrable (D.density (a w)) ∧
      Jet R M (marginal (D.density (a w))) := by
  obtain ⟨L,hL,_,ht⟩ := H.transport ho hK hk a ha hs
  obtain ⟨R,M,hj⟩ := marginal_jets hP ho hU hL (fun w => D.density (a w))
    (fun w hw => (ht w hw).2) (fun w hw => (ht w hw).1)
  refine ⟨R,M,fun w hw => ⟨?_,?_,hj w hw⟩⟩
  · intro v hv
    rw [H.frame_eq] at hv
    exact hk (hs w (hU hw) (subset_tsupport _ hv))
  · obtain ⟨h₁,h₂⟩ := ht w (hU hw)
    have hc : Continuous (D.density (a w)) := continuous_iff_continuousAt.mpr fun v =>
      (h₂ v).continuousAt.comp (f:=fun t => (w,t)) (by fun_prop)
    exact hc.integrable_of_hasCompactSupport (hL.of_isClosed_subset isClosed_closure h₁)

end Polygon.Transfer.NormalForm.Sectors.CornerPlan

