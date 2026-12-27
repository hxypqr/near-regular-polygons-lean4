import Polygon.OrbitGramReduce

/-! # Exact sum of squares with analytic dependence on all parameters -/
noncomputable section
namespace Polygon.Transfer.NormalForm.Sectors.Gram
open Real Filter Topology
open scoped ContDiff
variable {D : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] {m : ℕ} {d : D}

structure Square (B : Field D m) (d : D) (A : D → Vec m → Vec m) : Prop where
  form : ∀ᶠ t in 𝓝 d, ∀ x, B t x x = ∑ i, A t x i ^ 2
  scale : ∀ t (r : ℝ) x, A t (r • x) = r • A t x
  smooth : ∀ x : D → Vec m, ContDiffAt ℝ ω x d →
    ContDiffAt ℝ ω (fun t => A t (x t)) d

theorem root_family {B : Field D m} {I : Set D} (h : ∀ t ∈ I, Positive B t) :
    ∃ A, ∀ t ∈ I, Square B t A := by
  induction m with
  | zero =>
    refine ⟨fun _ _ => 0,?_⟩
    intro d hd
    have H := h d hd
    refine ⟨?_,fun _ _ _ => (smul_zero _).symm,fun _ _ => contDiffAt_const⟩
    filter_upwards with t x
    have h := H.scale t 0 x x
    have hx : x = 0 := Subsingleton.elim _ _
    simpa [hx] using h
  | succ m ih =>
    obtain ⟨A,hA⟩ := ih (B:=lower B) (fun t ht => (h t ht).reduce)
    refine ⟨fun t x => Fin.cons (first B t x) (A t (drop x)),?_⟩
    intro d hd'
    have ha := hA d hd'
    have H := h d hd'
    have he : ContDiffAt ℝ ω (lead B) d := H.smooth _ _ contDiffAt_const contDiffAt_const
    refine ⟨?_,?_,?_⟩
    · filter_upwards [he.continuousAt.eventually (lt_mem_nhds H.lead_pos),ha.form] with t ht hu x
      rw [H.eliminate ht,hu,Fin.sum_univ_succ]
      simp
    · intro t r x
      have hr : drop (r • x) = r • drop x := rfl
      funext i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero,Pi.smul_apply,smul_eq_mul,first,hr,H.coef_scale]
        ring
      | succ i => simp [hr,ha.scale]
    · intro x hx
      have hd : ContDiffAt ℝ ω (fun t => drop (x t)) d :=
        contDiffAt_pi.mpr (fun i => (contDiffAt_pi.mp hx) i.succ)
      apply contDiffAt_pi.mpr
      intro i
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero]
        exact (he.sqrt H.lead_pos.ne').mul (((contDiffAt_pi.mp hx) 0).add (H.coef_smooth hd))
      | succ i =>
        simp only [Fin.cons_succ]
        exact (contDiffAt_pi.mp (ha.smooth _ hd)) i

theorem root_exists {B : Field D m} (H : Positive B d) : ∃ A, Square B d A := by
  obtain ⟨A,h⟩ := root_family (B:=B) (I:={t | Positive B t}) fun _ ht => ht
  exact ⟨A,h d H⟩

end Polygon.Transfer.NormalForm.Sectors.Gram

