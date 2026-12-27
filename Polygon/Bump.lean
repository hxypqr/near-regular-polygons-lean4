import Polygon.Variational

/-! Trial spaces of every finite dimension inside a planar convex body.
Use disjoint smooth bumps. The upper Rayleigh constant is the maximum
of the individual constants, independently of the coefficients. -/
noncomputable section
namespace Polygon.Trials
open Filter Topology MeasureTheory Set Metric
open scoped ContDiff
set_option maxHeartbeats 1400000

def mass (u : Plane → ℝ) := ∫ x, (u x)^2
def energy (u : Plane → ℝ) := ∫ x, ‖fderiv ℝ u x‖^2

structure Smooth (u : Plane → ℝ) : Prop where
  cd : ContDiff ℝ ∞ u
  cp : HasCompactSupport u

variable {u v : Plane → ℝ}

lemma Smooth.mass_int (h : Smooth u) : Integrable (fun x => (u x)^2) := by
  apply (h.cd.continuous.pow 2).integrable_of_hasCompactSupport
  simpa [pow_two, Pi.mul_def] using (show HasCompactSupport (u*u) from h.cp.mul_right)

lemma mass_nonneg (u : Plane → ℝ) : 0 ≤ mass u :=
  integral_nonneg fun _ => sq_nonneg _

lemma Smooth.energy_int (h : Smooth u) : Integrable (fun x => ‖fderiv ℝ u x‖^2) := by
  have hcont : Continuous (fun x => ‖fderiv ℝ u x‖^2) := ((h.cd.continuous_fderiv (by simp)).norm).pow 2
  apply hcont.integrable_of_hasCompactSupport
  have h1 := (h.cp.fderiv ℝ).norm.comp_left (g := fun x : ℝ => x^2) (by simp)
  simpa only [Function.comp_def] using h1

lemma Smooth.scale (h : Smooth u) (a : ℝ) : Smooth (a • u) :=
  ⟨h.cd.const_smul a, h.cp.comp_left (g := fun x => a • x) (by simp)⟩

lemma mass_scale (a : ℝ) (v : Plane → ℝ) : mass (a • v) = a^2 * mass v := by
  simp only [mass, Pi.smul_apply, smul_eq_mul, mul_pow, integral_const_mul]

lemma energy_scale (a : ℝ) (h : Smooth v) : energy (a • v) = a^2 * energy v := by
  have hd := h.cd.differentiable (by simp)
  simp only [energy, fderiv_const_smul (hd _) a, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, integral_const_mul]

lemma away {x : Plane} (h : x ∉ tsupport u) : u x = 0 ∧ fderiv ℝ u x = 0 := by
  have he := notMem_tsupport_iff_eventuallyEq.mp h
  exact ⟨he.eq_of_nhds, by rw [he.fderiv_eq]; simp⟩

lemma add_disjoint (hu : Smooth u) (hv : Smooth v) (h : Disjoint (tsupport u) (tsupport v)) :
    mass (u+v) = mass u + mass v ∧ energy (u+v) = energy u + energy v := by
  have hw (x : Plane) : (u x = 0 ∧ fderiv ℝ u x = 0) ∨ (v x = 0 ∧ fderiv ℝ v x = 0) := by
    by_cases hx : x ∈ tsupport u
    · exact .inr (away (Set.disjoint_left.mp h hx))
    exact .inl (away hx)
  constructor
  · unfold mass
    rw [← integral_add hu.mass_int hv.mass_int]
    apply integral_congr_ae
    filter_upwards with x
    rcases hw x with ⟨hz,_⟩ | ⟨hz,_⟩ <;> simp [hz]
  · unfold energy
    rw [← integral_add hu.energy_int hv.energy_int]
    apply integral_congr_ae
    filter_upwards with x
    rw [fderiv_add (hu.cd.differentiable (by simp) x) (hv.cd.differentiable (by simp) x)]
    rcases hw x with ⟨_,hz⟩ | ⟨_,hz⟩ <;> simp [hz]

lemma fresh (K : Body) {F : Set Plane} (hf : IsCompact F) (hs : F ⊆ interior K.pts) :
    ∃ (x : Plane) (v : Plane → ℝ), x ∉ F ∧ v x = 1 ∧ Smooth v ∧
      tsupport v ⊆ interior K.pts \ F := by
  have hn : ¬interior K.pts ⊆ F := by
    intro h
    have he := Set.Subset.antisymm hs h
    have hc : IsClopen F := ⟨hf.isClosed, he.symm ▸ isOpen_interior⟩
    exact hf.ne_univ (hc.eq_univ (K.inside.mono h))
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  obtain ⟨v,hv,hcp,hcd,_,he⟩ := exists_contDiff_tsupport_subset (n := ⊤)
    ((isOpen_interior.sdiff hf.isClosed).mem_nhds (show x ∈ interior K.pts \ F from ⟨hx,hx'⟩))
  exact ⟨x,v,hx',he,⟨hcd,hcp⟩,hv⟩

theorem space (K : Body) (j : ℕ) :
    ∃ (V : Submodule ℝ (Plane → ℝ)) (F : Set Plane) (c : ℝ),
      FiniteDimensional ℝ V ∧ Module.finrank ℝ V = j ∧ IsCompact F ∧ F ⊆ interior K.pts ∧
      ∀ u ∈ V, Smooth u ∧ tsupport u ⊆ F ∧ energy u ≤ c * mass u := by
  induction j with
  | zero =>
    refine ⟨⊥, ∅, 0, by infer_instance, by simp, isCompact_empty, empty_subset _, ?_⟩
    intro u hu
    have hu0 : u = 0 := by simpa using hu
    subst u
    exact ⟨⟨contDiff_const, by simp [HasCompactSupport, tsupport]⟩, by simp [tsupport], by simp [energy]⟩
  | succ j ih =>
    obtain ⟨V,F,c,hfin,hd,hf,hs,hb⟩ := ih
    obtain ⟨x,v,hx,h1,hv,hsub⟩ := fresh K hf hs
    have hv0 : v ≠ 0 := by intro h; simp [h] at h1
    have hi : Disjoint V (ℝ ∙ v) := by
      apply Submodule.disjoint_span_singleton.mpr
      intro h
      have hz := (away (u := v) (x := x) (fun hu => hx ((hb v h).2.1 hu))).1
      exact False.elim (one_ne_zero (h1.symm.trans hz))
    have hm : 0 < mass v :=
      integral_pos_of_integrable_nonneg_nonzero (hv.cd.continuous.pow 2) hv.mass_int
        (fun _ => sq_nonneg _) (x := x) (by simp [h1])
    let C := max c (energy v / mass v)
    refine ⟨V ⊔ ℝ ∙ v, F ∪ tsupport v, C, by infer_instance, ?_,
      hf.union hv.cp, union_subset hs (hsub.trans sdiff_subset), ?_⟩
    · have h := Submodule.finrank_sup_add_finrank_inf_eq V (ℝ ∙ v)
      rw [hi.eq_bot, hd, finrank_span_singleton hv0] at h
      simpa using h
    intro f h
    obtain ⟨u,hu,w,hw,rfl⟩ := Submodule.mem_sup.mp h
    obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp hw
    obtain ⟨hcu,hu',he⟩ := hb u hu
    have hs' : tsupport (a • v) ⊆ tsupport v := tsupport_smul_subset_right (fun _ => a) v
    have hcv := hv.scale a
    refine ⟨⟨hcu.cd.add hcv.cd, hcu.cp.add hcv.cp⟩,
      (tsupport_add u (a • v)).trans (union_subset_union hu' hs'),?_⟩
    have hdis : Disjoint (tsupport u) (tsupport (a • v)) :=
      disjoint_left.mpr fun _ a1 a2 => (hsub (hs' a2)).2 (hu' a1)
    obtain ⟨h₁,h₂⟩ := add_disjoint hcu hcv hdis
    rw [h₂,h₁,mul_add,energy_scale a hv,mass_scale]
    refine add_le_add (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mass_nonneg u))) ?_
    have he' : energy v ≤ C * mass v := (div_le_iff₀ hm).mp (le_max_right _ _)
    rw [mul_left_comm C]
    exact mul_le_mul_of_nonneg_left he' (sq_nonneg _)

theorem exists_admissible (K : Body) (j : ℕ) : ∃ c, admissible K j c := by
  obtain ⟨V,F,c,hfin,hd,_,hsub,h⟩ := space K (j+1)
  refine ⟨c,V,hfin,hd,?_⟩
  intro u hu
  obtain ⟨hcu,hs,he⟩ := h u hu
  exact ⟨hcu.cd,hcu.cp,hs.trans hsub,he⟩

end Polygon.Trials
