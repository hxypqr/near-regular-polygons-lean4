import Polygon.HeatGermMinimal

/-! # Invariant analytic germs and the unnormalized heat traces on the slice -/
noncomputable section
namespace Polygon.HeatSample
open OrbitFactor OrbitMark Filter Topology Set MeasureTheory
variable {n : ℕ} [NeZero n] {R : Body} {ι : Type} [Fintype ι] {m : ℕ}

/-- Analytic generation at the regular polygon, expressed using representatives. -/
def GeneratesGerms (a : space n → Fin m → ℝ) : Prop :=
  AnalyticAt ℝ a 0 ∧ (∀ g, ∀ᶠ x in 𝓝 (0:space n), a (action n g x) = a x) ∧
  ∀ f : space n → ℝ, AnalyticAt ℝ f 0 →
    (∀ g, ∀ᶠ x in 𝓝 (0:space n), f (action n g x) = f x) →
    ∃ ψ : (Fin m → ℝ) → ℝ, AnalyticAt ℝ ψ (a 0) ∧
      ∀ᶠ x in 𝓝 (0:space n), f x = ψ (a x)

theorem GeneratesGerms.card {a : space n → Fin m → ℝ} (h : GeneratesGerms a)
    (A : Invariants n ι) : Fintype.card ι ≤ m := by
  refine minimal_card A a h.1 h.2.1 fun i =>
    h.2.2 _ (analytic_poly (A.generates.1 i)) ?_
  intro g
  exact Eventually.of_forall fun x => A.invariant i g x

def observations (hn : 3 ≤ n) (hR : Regular n R) (t : Fin m → ℝ) (x : space n) :=
  fun i => heat (body hn hR x) (t i)

def normalizeTimes (t : Fin m → ℝ) (y : Fin m → ℝ) := fun i => 4*Real.pi*t i*y i

omit [NeZero n] in
theorem normalizeTimes_analytic (t y : Fin m → ℝ) : AnalyticAt ℝ (normalizeTimes t) y := by
  apply AnalyticAt.pi (f:=fun i (z : Fin m → ℝ) => 4*Real.pi*t i*z i)
  intro i
  let p : Row (Fin m) := ContinuousLinearMap.proj i
  exact (show AnalyticAt ℝ (fun _ : Fin m → ℝ => 4*Real.pi*t i) y from analyticAt_const).mul (p.analyticAt y)

theorem observations_analytic (hn : 3 ≤ n) (hR : Regular n R)
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) : AnalyticAt ℝ (observations hn hR t) 0 := by
  apply AnalyticAt.pi (f:=fun i x => heat (body hn hR x) (t i))
  intro i
  have hp : 4*Real.pi*t i ≠ 0 := by have := ht i; positivity
  have h := ((Tail.marked_estimates hn hR).expansion _ (ht i)).analyticAt
  have hc : AnalyticAt ℝ (fun _ : space n => (4*Real.pi*t i)⁻¹) 0 := analyticAt_const
  exact (hc.mul h).congr (Eventually.of_forall fun x => inv_mul_cancel_left₀ hp _)

theorem observations_invariant (hn : 3 ≤ n) (hR : Regular n R) (t : Fin m → ℝ)
    (g : DihedralGroup n) (x : space n) :
    observations hn hR t (action n g x) = observations hn hR t x := by
  funext i
  simp only [observations,heat,eigen_congr (body_congr hn hR x g)]

theorem heat_factor (hn : 3 ≤ n) (hR : Regular n R) (A : Invariants n ι)
    {t : Fin m → ℝ} (ht : ∀ i, 0 < t i) :
    ∃ F : (ι → ℝ) → Fin m → ℝ, AnalyticAt ℝ F 0 ∧
      (∀ i, HasStrictFDerivAt (fun u => F u i)
        ((Tail.marked_estimates hn hR).marked.fullRow A (t i)) 0) ∧
      ∀ᶠ x in 𝓝 (0:space n), normalizeTimes t (observations hn hR t x) = F (coords A.p x) := by
  obtain ⟨F,hF,_,he⟩ := vector_factor A (normalizeTimes t ∘ observations hn hR t)
    ((normalizeTimes_analytic t _).comp (observations_analytic hn hR ht))
    (fun g => Eventually.of_forall fun x => congrArg (normalizeTimes t) (observations_invariant hn hR t g x))
  refine ⟨F,hF,fun i => ?_,he⟩
  let p : Row (Fin m) := ContinuousLinearMap.proj i
  exact A.projection.derivative A.generates.1 A.degrees
    ((Tail.marked_estimates hn hR).expansion _ (ht i))
    ((p.analyticAt _).comp hF) (he.mono fun _ hx => congrFun hx i)

end Polygon.HeatSample
