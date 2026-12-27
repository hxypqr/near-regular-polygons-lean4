import Polygon.HeatSampleBasis

/-! # Minimal number of analytic invariant measurements

Factor the proposed measurements through centered polynomial generators.
Any recovery of a generator fixes a row of the derivative of the resulting
composition, because products of two centered generators project to zero.
This gives injectivity of the measurement derivative in generator coordinates.
-/

noncomputable section
namespace Polygon.HeatSample
open Filter Topology OrbitMark OrbitFactor

variable {n : ℕ} [NeZero n] {ι : Type} [Fintype ι]

theorem vector_factor (A : Invariants n ι) {κ : Type} [Fintype κ]
    (a : space n → κ → ℝ) (ha : AnalyticAt ℝ a 0)
    (hi : ∀ g, ∀ᶠ x in 𝓝 (0:space n), a (action n g x) = a x) :
    ∃ b : (ι → ℝ) → κ → ℝ, AnalyticAt ℝ b 0 ∧ b 0 = a 0 ∧
      ∀ᶠ x in 𝓝 (0:space n), a x = b (coords A.p x) := by
  have hf (i : κ) : ∃ F : (ι → ℝ) → ℝ, AnalyticAt ℝ F 0 ∧
      ∀ᶠ x in 𝓝 (0:space n), a x i = F (coords A.p x) := by
    let p : Row κ := ContinuousLinearMap.proj i
    exact factor (V:=↥(space n)) (G:=DihedralGroup n) A.generates A.invariant
      (f:=fun x => a x i) ((p.analyticAt _).comp ha)
      (fun g => (hi g).mono fun x hx => congrFun hx i)
  choose b hb he using hf
  have hu : ∀ᶠ x in 𝓝 (0:space n), a x = fun i => b i (coords A.p x) :=
    (eventually_all.mpr he).mono fun _ h => funext h
  refine ⟨fun y i => b i y,AnalyticAt.pi hb,?_,hu⟩
  simpa only [coords_zero] using hu.self_of_nhds.symm

theorem recovered_row (A : Invariants n ι) (i : ι) {F : (ι → ℝ) → ℝ}
    (hF : AnalyticAt ℝ F 0)
    (he : ∀ᶠ x in 𝓝 (0:space n), A.p i x = F (coords A.p x)) :
    HasFDerivAt F (ContinuousLinearMap.proj i : Row ι) 0 := by
  let p : Row ι := ContinuousLinearMap.proj i
  have ha : AnalyticAt ℝ (A.p i) 0 := analytic_poly (A.generates.1 i)
  obtain ⟨S,hS⟩ := ha
  have ht := A.projection.derivative A.generates.1 A.degrees hS hF he
  have hq : AnalyticAt ℝ (fun y => p y + A.p i 0) 0 := (p.analyticAt _).add analyticAt_const
  have hc : ∀ᶠ x in 𝓝 (0:space n), A.p i x = p (coords A.p x) + A.p i 0 :=
    Eventually.of_forall fun x => (sub_add_cancel (A.p i x) _).symm
  have hv := A.projection.derivative A.generates.1 A.degrees hS hq hc
  have hu : HasFDerivAt (fun y => p y + A.p i 0) p 0 := p.hasFDerivAt.add_const _
  rw [hv.hasFDerivAt.unique hu] at ht
  exact ht.hasFDerivAt

theorem minimal_card (A : Invariants n ι) {k : ℕ}
    (a : space n → Fin k → ℝ) (ha : AnalyticAt ℝ a 0)
    (hi : ∀ g, ∀ᶠ x in 𝓝 (0:space n), a (action n g x) = a x)
    (hg : ∀ i, ∃ f : (Fin k → ℝ) → ℝ, AnalyticAt ℝ f (a 0) ∧
      ∀ᶠ x in 𝓝 (0:space n), A.p i x = f (a x)) :
    Fintype.card ι ≤ k := by
  obtain ⟨b,hb,hb₀,he⟩ := vector_factor A a ha hi
  have hinj : Function.Injective (fderiv ℝ b 0) := by
    intro x y hxy
    funext i
    obtain ⟨f,hf,hg'⟩ := hg i
    rw [←hb₀] at hf
    have hrow := recovered_row A i (hf.comp hb) (by
      filter_upwards [hg',he] with z hz he'
      rw [hz,he',Function.comp_apply])
    have hchain := hf.differentiableAt.hasFDerivAt.comp 0 hb.differentiableAt.hasFDerivAt
    have hd := hrow.unique hchain
    change (ContinuousLinearMap.proj i : Row ι) x = (ContinuousLinearMap.proj i : Row ι) y
    rw [hd,ContinuousLinearMap.comp_apply,ContinuousLinearMap.comp_apply,hxy]
  have h := LinearMap.finrank_le_finrank_of_injective (f:=(fderiv ℝ b 0).toLinearMap) hinj
  simpa only [Module.finrank_pi,Fintype.card_fin] using h

end Polygon.HeatSample
