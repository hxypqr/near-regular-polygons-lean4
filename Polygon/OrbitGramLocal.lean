import Polygon.OrbitGramInverse

/-! # A common inverse and density on an open stationary patch -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Gram
open Real Filter Topology
open scoped ContDiff
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℕ} {d : D}

variable {B : Field (D × Vec m) m} {A : D × Vec m → Vec m → Vec m}

variable {g : D × Vec m → D × Vec m}

lemma Inverse.recenter [FiniteDimensional ℝ D] (I : Inverse A d g) :
    ∀ᶠ v : D × Vec m in 𝓝 (d,0), v.2 = 0 → Square B (v.1,0) A → Inverse A v.1 g := by
  filter_upwards [I.left.eventually_nhds,I.right.eventually_nhds,I.analytic.eventually (by simp)]
    with v hl hr ha
  rcases v with ⟨t,z⟩
  change z = 0 → _
  rintro rfl S
  have hfix := hl.self_of_nhds
  rw [S.fixed] at hfix
  refine ⟨hfix,ha,hl,hr,?_⟩
  have hf := (S.analytic.differentiableAt (by simp)).hasFDerivAt
  have hg := (ha.differentiableAt (by simp)).hasFDerivAt
  have hj : HasFDerivAt g (fderiv ℝ g (t,0)) (normal A (t,0)) := by rw [S.fixed]; exact hg
  have he := (hj.comp (t,0) hf).congr_of_eventuallyEq (show id =ᶠ[𝓝 (t,0)] g ∘ normal A from
    EventuallyEq.symm hl)
  have he' := he.unique (hasFDerivAt_id _)
  simp only [ContinuousLinearMap.det,← LinearMap.det_comp]
  rw [show (fderiv ℝ g (t,0)).toLinearMap.comp (fderiv ℝ (normal A) (t,0)).toLinearMap =
    LinearMap.id from congrArg ContinuousLinearMap.toLinearMap he',LinearMap.det_id]

theorem Inverse.local_patch [FiniteDimensional ℝ D] (I : Inverse A d g) (S : Square B (d,0) A)
    {P : D × Vec m → Prop} (hP : ∀ᶠ v in 𝓝 (d,0), P v) :
    ∃ U : Set (D × Vec m), IsOpen U ∧ (d,0) ∈ U ∧ g '' U ∈ 𝓝 (d,0) ∧ Set.InjOn g U ∧
      ∀ v ∈ U, ContDiffAt ℝ ω g v ∧ (fderiv ℝ g v).det ≠ 0 ∧ normal A (g v) = v ∧
      P v ∧ P (g v) ∧ (v.2 = 0 → Square B (v.1,0) A → Inverse A v.1 g) := by
  have hg : Tendsto g (𝓝 (d,0)) (𝓝 (d,0)) := by
    simpa only [I.fixed] using I.analytic.continuousAt.tendsto
  have hj : ContinuousAt (fun v => (fderiv ℝ g v).det) (d,0) :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (I.analytic.fderiv_right
      (show (ω : WithTop ℕ∞) + 1 ≤ ω by simp)).continuousAt
  have hn := hj.eventually (eventually_ne_nhds (left_ne_zero_of_mul_eq_one I.jac))
  obtain ⟨U,hU,ho,hz⟩ := mem_nhds_iff.mp ((I.analytic.eventually (by simp)).and
    (hn.and (I.right.and (hP.and ((hg.eventually hP).and (I.recenter (B:=B)))))))
  refine ⟨U,ho,hz,?_,?_,fun _ hv => hU hv⟩
  · have hf : Tendsto (normal A) (𝓝 (d,0)) (𝓝 (d,0)) := by
      simpa only [S.fixed] using S.analytic.continuousAt.tendsto
    filter_upwards [I.left,hf (ho.mem_nhds hz)] with v hv hv'
    exact ⟨_,hv',hv⟩
  · intro x hx y hy he
    exact (hU hx).2.2.1.symm.trans ((congrArg (normal A) he).trans (hU hy).2.2.1)

end Polygon.Transfer.NormalForm.Sectors.Gram

